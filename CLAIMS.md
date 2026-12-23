# Claims & Verification Ledger (`CLAIMS.md`)

**Repository:** `0thernes/erdos-142-coset-derangement-z6-and-allk-gvn`  
**Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`)  
**Status:** Machine-checked in Lean 4.36.0 (`zero Mathlib`) + `leanchecker --fresh` + zero-float Python oracle. **Not peer reviewed.**

| ID | Claim Summary | Epistemic Class | Lean Declaration(s) | Independent Oracle Check | Status |
|---|---|---|---|---|---|
| C01 | $r_4((\mathbb{Z}/6\mathbb{Z})^n) \le 4 \cdot 5.62^n + 3^n \le 5 \cdot 5.62^n$ for all $n \ge 1$ | B (New Theorem) | `Challenge.target_r4_z6_explicit_562` | `verify_coset_derangement.py` (`r4_heavy`, `r4_light`, exact $n=1\dots 15$) | Verified |
| C02 | $r_5((\mathbb{Z}/6\mathbb{Z})^n) \le 4 \cdot 5.70^n + 3^n \le 5 \cdot 5.70^n$ for all $n \ge 1$ | B (New Theorem) | `Challenge.target_r5_z6_explicit_570` | `verify_coset_derangement.py` (`r5_heavy`, `r5_light`, exact $n=1\dots 15$) | Verified |
| C03 | $r_6((\mathbb{Z}/6\mathbb{Z})^n) \le 4 \cdot 5.75^n + 3^n \le 5 \cdot 5.75^n$ for all $n \ge 1$ (zero Fox–Lovász) | B (New Theorem) | `Challenge.target_r6_z6_explicit_elementary_575` | `verify_coset_derangement.py` (`r6_heavy`, exact $n=1\dots 15$) | Verified |
| C04 | Strict improvement over Pach & Palincza (2022) $5.709^n$ ($5.62 < 5.70 < 5.709$, $>31.6\%$ faster decay for $r_4$) | B (Exact Certificate) | `Challenge.target_strict_improvement_pach_palincza` | `verify_coset_derangement.py` (pure integer inequality) | Verified (0 axioms) |
| C05 | Uniform unbalanced $\mathrm{Fin}\, M \times \mathbb{F}_3^n$ bounds ($2.81^n$ for $r_4$, $2.85^n$ for $r_5$) & all moduli $6t$ ($t \ge 1$) | B (New Theorem) | `Challenge.target_r4_unbalanced_explicit_281`, `target_r5_unbalanced_explicit_285`, `target_r{4,5,6}_z6t_explicit_*` | `verify_coset_derangement.py` | Verified |
| C06 | Non-abelian 2-torsion group extension $G \times \mathbb{F}_3^n$ + concrete non-abelian $S_3$ instance | B + F (New Theorem + Non-Vacuity) | `Challenge.target_nonabelian_group_f3_r4`, `s3_is_nonabelian` | `verify_coset_derangement.py` (`S_3` Cayley check) | Verified |
| C07 | Odd-step 3-AP-free exponential savings in $\mathbb{F}_2^n \times \mathbb{F}_p^n$ ($p=5 \to 9.20^n$, $p=7 \to 12.80^n$) | B (New Theorem) | `Challenge.target_oddPrime_p5_explicit_920`, `target_oddPrime_p7_explicit_1280` | `verify_coset_derangement.py` (`p5_*`, `p7_*`) | Verified |
| C08 | Universal Complement-Cap lower bound $(2^n - 2)\|C\| + 3^n$ & $r_4((\mathbb{Z}/6\mathbb{Z})^3) \ge 81 > 72$ | B (New Theorem) | `Challenge.target_complement_cap_lower_bound`, `r4_z6_3_ge_81` | `verify_coset_derangement.py` (brute 46,656-AP check on 81-set) | Verified |
| C09 | Universal 2-fiber intersection pigeonhole $\|F_r\| + \|F_s\| \le 3^n + 1$ & at most one super-half fiber | B (New Theorem) | `Challenge.target_two_fiber_pigeonhole_and_superhalf` | Structural consequence checked on witnesses | Verified |
| C10 | Exact composite extremals $r_4(\mathbb{Z}/6\mathbb{Z})=4$, $r_5(\mathbb{Z}/6\mathbb{Z})=4$, $r_6(\mathbb{Z}/6\mathbb{Z})=5$, $r_5((\mathbb{Z}/6\mathbb{Z})^2)=19$, $r_6((\mathbb{Z}/6\mathbb{Z})^2)=25$ | B + E (New Extremal + Pach–Palincza Thm 1.2) | `Challenge.target_exact_1d_and_2d_extremals` | `verify_coset_derangement.py` (exhaustive 1D, $L_2$, `compat5`, 2D witnesses) | Verified |
| C11 | All-$k$, ALL-SLOT (`min_i`), all-coprime-$N$ Generalized von Neumann Theorem | E (Formalization / Fidelity Closure) | `Challenge.target_generalized_von_neumann_all_k_all_slot` | `verify_coset_derangement.py` (all-slot tests $N=5,7,25$) | Verified |
| C12 | Universal all-$k$ indicator telescoping & $k$-AP-free $U^{k-1}$ lower bound (+ $k=5$, $\gcd(6,N)=1$ & prime $p \ge 7$) | E (Formalization / Subsumption) | `Challenge.target_kap_free_gowers_lower_bound_all_k`, `target_k5_coprime6_and_prime7_corollaries` | `verify_coset_derangement.py` (exact telescoping + $k=5, N=7$ $U^4$) | Verified |
| C13 | Falsifiable controls (single-fiber $3^n$ obstruction, non-abelian $S_3$, prime $7$ & composite $25$ $U^4 > 0$, live tamper test) | F (Controls) | `Challenge.target_nonvacuity_and_controls` | `verify_coset_derangement.py --tamper-test` | Verified |
| C14 | Erdős Problem #142 (asymptotic integer $r_k(N)$) and $r_4(\mathbb{F}_5^n)$ | **OPEN (Non-Claim)** | N/A | N/A | **OPEN** |
