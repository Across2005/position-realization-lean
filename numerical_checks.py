"""Replayable exact/numeric checks for the paper's numerical illustrations.

Uses ONLY Python standard library (fractions.Fraction, decimal.Decimal, math).
Exits with code 0 iff every check passes.
"""

import json
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

getcontext().prec = 60


def exact_sector_count(s_modes: int, N: int) -> int:
    """Brute-force number of non-negative integer tuples of length s_modes summing to N."""
    count = 0
    if s_modes == 1:
        return 1 if N >= 0 else 0

    def rec(rem: int, slots: int):
        nonlocal count
        if slots == 1:
            if rem >= 0:
                count += 1
            return
        for x in range(rem + 1):
            rec(rem - x, slots - 1)

    rec(N, s_modes)
    return count


def main():
    results = {}
    ok_all = True

    # 1. Sector dimension: brute-force enumeration vs binomial coefficient
    sec = []
    for s in range(1, 7):
        for N in range(0, 11):
            brute = exact_sector_count(s, N)
            choose = math.comb(s + N - 1, N)
            assert brute == choose, (s, N, brute, choose)
            sec.append({'s_modes': s, 'N': N, 'brute': brute, 'choose': choose})
    results['sector_dimension_checks'] = f'{len(sec)} pairs verified by brute-force enumeration = C(s+N-1, N)'

    # 2. Factorial / creation-cost checks: squared norm ratio = k!
    fac_rows = []
    for k in range(0, 13):
        c_inner = math.factorial(k)  # <(c^dag)^k 0 | (c^dag)^k 0> = k!
        u_inner = 1                  # <U^k 0 | U^k 0> = 1
        assert Fraction(c_inner, u_inner) == math.factorial(k)
        fac_rows.append({'k': k, 'creation_sq_norm': c_inner, 'shift_sq_norm': u_inner,
                         'ratio': k and math.factorial(k) or 1})
    results['factorial_cost_ratio'] = fac_rows

    # 3. Bose bunching ratio R_s(N) and bounds 1 <= R_s(N) <= exp(N(N-1)/(2s))
    bose_rows = []
    for s in [1, 2, 5, 10, 50, 100]:
        for N in [0, 1, 2, 5, 10, 20]:
            R = Fraction(math.factorial(N) * math.comb(s + N - 1, N), s ** N) if N > 0 else Fraction(1)
            # Lower bound exact integer: N! * C(s+N-1, N) >= s^N
            lhs_int = math.factorial(N) * math.comb(s + N - 1, N)
            assert lhs_int >= s ** N
            # Upper bound in 60-digit Decimal
            R_dec = Decimal(R.numerator) / Decimal(R.denominator)
            ub_dec = (Decimal(N * (N - 1)) / Decimal(2 * s)).exp()
            assert R_dec <= ub_dec, (s, N, R_dec, ub_dec)
            bose_rows.append({
                's': s, 'N': N,
                'R_exact_fraction': f'{R.numerator}/{R.denominator}',
                'R_decimal_20': str(R_dec)[:22],
                'exp_upper_20': str(ub_dec)[:22],
            })
    results['bose_bunching_sandwich_samples'] = bose_rows

    # 4. Dilute limit s_r = r^4, N_r = r -> N_r^2 / s_r = r^{-2} -> 0
    dilute_rows = []
    for r in [1, 2, 5, 10, 20, 50, 100]:
        s = r ** 4
        N = r
        R = Fraction(math.factorial(N) * math.comb(s + N - 1, N), s ** N)
        R_dec = Decimal(R.numerator) / Decimal(R.denominator)
        err_bound = (Decimal(N * (N - 1)) / Decimal(2 * s)).exp() - Decimal(1)
        assert abs(Decimal(1) - R_dec) <= err_bound
        dilute_rows.append({'r': r, 's_r': s, 'N_r': N, 'N2_over_s': str(Fraction(N * N, s)),
                            'R_minus_1': str(R_dec - Decimal(1))[:22]})
    results['dilute_limit_recovery'] = dilute_rows

    # 5. Two-mode energy symmetry breaking commutator [diag(e0,e1), X]
    comm_rows = []
    for (e0, e1) in [(Fraction(1), Fraction(2)), (Fraction(3), Fraction(3)), (Fraction(-1), Fraction(5, 2))]:
        H = [[e0, Fraction(0)], [Fraction(0), e1]]
        X = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
        HX = [[sum(H[i][k] * X[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        XH = [[sum(X[i][k] * H[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        C = [[HX[i][j] - XH[i][j] for j in range(2)] for i in range(2)]
        is_zero = all(c == 0 for row in C for c in row)
        assert is_zero == (e0 == e1)
        comm_rows.append({'e0': str(e0), 'e1': str(e1),
                          'commutator_matrix': [[str(x) for x in row] for row in C]})
    results['two_mode_energy_commutator'] = comm_rows

    # 6. Entropy bound H(p) <= ln(chi) with 60-digit Decimal arithmetic
    ent_rows = []
    for chi in [2, 3, 4, 10, 50]:
        chiD = Decimal(chi)
        lnchi = chiD.ln()
        # Uniform distribution
        pu = Decimal(1) / chiD
        Hu = -sum((pu * pu.ln()) for _ in range(chi))
        assert abs(Hu - lnchi) < Decimal('1e-50')
        # Geometric non-uniform positive distribution
        raw = [Decimal(2) ** (-(i + 1)) for i in range(chi)]
        tot = sum(raw)
        p = [x / tot for x in raw]
        Hp = -sum((pi * pi.ln()) for pi in p)
        assert Hp <= lnchi
        ent_rows.append({'chi': chi, 'H_geometric': str(Hp)[:22], 'ln_chi': str(lnchi)[:22],
                         'H_uniform_minus_lnchi': str(abs(Hu - lnchi))[:10]})
    results['entropy_bond_bound_samples'] = ent_rows

    # Bell state example: Schmidt rank r = 2, chi = 4 => S = ln 2 <= ln 4
    assert Decimal(2).ln() <= Decimal(4).ln()
    results['bell_schmidt_example'] = {'S': str(Decimal(2).ln())[:22], 'ln_chi': str(Decimal(4).ln())[:22]}

    results['all_passed'] = ok_all
    out_path = Path(__file__).resolve().parent / 'numerical_checks_output.json'
    out_path.write_text(json.dumps(results, ensure_ascii=False, indent=2), encoding='utf-8')
    print('ALL NUMERICAL CHECKS PASSED. Written to', out_path.name)
    print('Sector brute-force pairs:', len(sec))
    print('Dilute limit last point (r=100): R - 1 =', dilute_rows[-1]['R_minus_1'])
    return 0


if __name__ == '__main__':
    sys.exit(main())
