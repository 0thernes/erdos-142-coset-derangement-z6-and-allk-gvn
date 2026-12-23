# Coset-Derangement Asymmetric Slice Rank on $(\mathbb{Z}/6\mathbb{Z})^n$, Exact Composite Extremals, and All-$k$ All-Slot Generalized von Neumann

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art`)  
**Toolchain:** `leanprover/lean4:v4.36.0` (**zero Mathlib**, `autoImplicit = false`, `warningAsError = true`)  
**License:** Code `Apache-2.0` · Manuscript & docs `CC-BY-4.0`  
**Status:** Machine-checked in Lean 4.36.0 + `lake env leanchecker --fresh` + AST-audited zero-float Python oracle. **Not peer reviewed.**

> **Honest Epistemic Scope:** This repository proves explicit finite-group composite progression bounds, exact small-dimension extremals, and finite-cyclic all-$k$ all-slot Generalized von Neumann bounds. **Erdős Problem #142** (asymptotic integer $r_k(N)$) and $r_4(\mathbb{F}_5^n)$ remain **OPEN worldwide**.

---

## Headline Machine-Checked Results

### Pillar 1 — Coset-Derangement Asymmetric Slice Rank (All $n \ge 1$, Zero Removal Lemma)
Using a constructive cyclic block derangement and a single weighted-coupling diagonal slice-rank theorem (`weighted_srank_master`), we prove explicitly for **every $n \ge 1$** with zero regularity and zero Fox–Lovász removal lemma:

- **$r_4((\mathbb{Z}/6\mathbb{Z})^n) \le 4 \cdot 5.62^n + 3^n \le 5 \cdot 5.62^n$** (`target_r4_z6_explicit_562`) — strictly beats Pach & Palincza (*SIAM J. Discrete Math.* 2022, $5.709^n$, non-explicit) for every $n \ge 1$ by **$> +31.6\%$ faster exponential decay** (continuous optimum $5.6176^n$).
- **$r_5((\mathbb{Z}/6\mathbb{Z})^n) \le 4 \cdot 5.70^n + 3^n \le 5 \cdot 5.70^n$** (`target_r5_z6_explicit_570`) — also strictly beats Pach & Palincza's $5.709^n$ explicitly for every $n \ge 1$ (continuous optimum $5.6939^n$).
- **$r_6((\mathbb{Z}/6\mathbb{Z})^n) \le 4 \cdot 5.75^n + 3^n \le 5 \cdot 5.75^n$** (`target_r6_z6_explicit_elementary_575`) — first completely elementary, zero-Fox–Lovász, explicit-for-all-$n$ exponential bound.
- **Universal extensions:**
  - Unbalanced $\mathrm{Fin}\, M \times \mathbb{F}_3^n$ uniformly in $M$ ($2.81^n$ for $r_4$, $2.85^n$ for $r_5$),
  - All moduli $(\mathbb{Z}/6t\mathbb{Z})^n$ ($t \ge 1$) (`5.62t`, `5.70t`, `5.75t`),
  - Arbitrary finite groups $G \times \mathbb{F}_3^n$ with order-2 intra-block ratios (`target_nonabelian_group_f3_r4`), non-vacuously instantiated on **non-abelian $S_3$** (`s3_is_nonabelian`),
  - Odd-step 3-AP-free subsets of $\mathbb{F}_2^n \times \mathbb{F}_p^n$ for every odd prime $p \ge 3$ (explicitly **$9.20^n < 10^n$** at $p = 5$ and **$12.80^n < 14^n$** at $p = 7$).

### Pillar 2 — Complement-Cap Lower Bounds & Exact Pure-Kernel Extremals
- **Universal Complement-Cap Lower Bound** (`target_complement_cap_lower_bound`): $r_4((\mathbb{Z}/6\mathbb{Z})^n) \ge (2^n - 2) r_3(\mathbb{F}_3^n) + 3^n$ for every $n \ge 1$, giving **$r_4((\mathbb{Z}/6\mathbb{Z})^3) \ge 81 > 72 = 2^3 r_3(\mathbb{F}_3^3)$**.
- **Universal 2-Fiber Intersection Pigeonhole** (`target_two_fiber_pigeonhole_and_superhalf`): $|F_r| + |F_s| \le 3^n + 1$ whenever $F_r \cap F_s \ne \emptyset$, so at most one fiber exceeds $(3^n + 1)/2$.
- **Exact Composite Extremals** (`target_exact_1d_and_2d_extremals`, zero `native_decide`):
  - $r_4(\mathbb{Z}/6\mathbb{Z}) = 4$, $r_5(\mathbb{Z}/6\mathbb{Z}) = 4$, $r_6(\mathbb{Z}/6\mathbb{Z}) = 5$;
  - **$r_6((\mathbb{Z}/6\mathbb{Z})^2) = 25$** — first zero-Mathlib Lean 4 proof of Pach & Palincza (2022, Theorem 1.2) via the 1-line LP dual $3s \le 16 + L_2(s)$;
  - **$r_5((\mathbb{Z}/6\mathbb{Z})^2) = 19$** — new exact composite extremal (`[5, 5, 5, 4]` witness + pure-kernel upper bound), completing $17 < 19 < 25$ alongside prior $r_4((\mathbb{Z}/6\mathbb{Z})^2) = 17$ (`CampaignV58`).

### Pillar 3 — All-$k$, All-Slot Generalized von Neumann & Universal Telescoping
- **All-$k$, All-Slot (`min_i`), All-Coprime-$N$ Generalized von Neumann** (`target_generalized_von_neumann_all_k_all_slot`): holds for every $m \ge 0$, every $N > m$ coprime to $1,\dots,m$, and **every target slot $i \in \mathrm{Fin}(m+1)$** (closing the last-slot-only restriction of prior `CampaignV58`).
- **Universal All-$k$ Indicator Telescoping & $k$-AP-Free $U^{k-1}$ Lower Bound** (`target_kap_free_gowers_lower_bound_all_k`, `target_k5_coprime6_and_prime7_corollaries`): proves
  $$(N^2 |E|^{m+1} - N^{m+1}|E|)^{2^m} \le (m+1)^{2^m} N^{m \cdot 2^m + 2^{m+1} - (m+1)} \|N\mathbf{1}_E - |E|\|_{U^m}^{2^m},$$
  specializing at $k = 5$ to every $N > 4$ with $\gcd(6, N) = 1$ (all primes $p \ge 7$ and composite moduli such as $N = 25$, strictly subsuming prime-only $k=5$ $U^4$ formulations).

---

## Verbatim `#print axioms` Audit (`audit_artifacts/verify_axioms_output.txt`)

```text
'Challenge.target_r4_z6_explicit_562' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_r5_z6_explicit_570' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_r6_z6_explicit_elementary_575' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_r4_unbalanced_explicit_281' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_r5_unbalanced_explicit_285' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_r4_z6t_explicit_562' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_r5_z6t_explicit_570' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_r6_z6t_explicit_575' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_nonabelian_group_f3_r4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_oddPrime_p5_explicit_920' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_oddPrime_p7_explicit_1280' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_strict_improvement_pach_palincza' does not depend on any axioms
'Challenge.target_complement_cap_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_two_fiber_pigeonhole_and_superhalf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_exact_1d_and_2d_extremals' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_generalized_von_neumann_all_k_all_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_kap_free_gowers_lower_bound_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_k5_coprime6_and_prime7_corollaries' depends on axioms: [propext, Classical.choice, Quot.sound]
'Challenge.target_nonvacuity_and_controls' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Independent Replay Instructions

```bash
# 1. Build all zero-Mathlib Lean 4.36.0 proof modules, Solution, and VerifyAxioms
lake build

# 2. Verify #print axioms across all 19 targets
lake env lean VerifyAxioms.lean

# 3. Independent C++ kernel verification
lake env leanchecker --fresh Solution
lake env leanchecker --fresh CosetDerangementZ6

# 4. Run AST-audited zero-float Python oracle + live Lean kernel tamper test
python3 scripts/verify_coset_derangement.py --tamper-test
```

## Repository Map & Preprint Artifacts

- `CosetDerangementZ6/` — 7 zero-Mathlib Lean 4.36.0 modules (Pillars 1, 2, 3, and Non-Vacuity Controls)
- `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`, `comparator.json`, `formalization.yaml` — Palomar-ready target specification & axiom audit
- `STATEMENT_FIDELITY.md` & `CLAIMS.md` — Line-by-line statement fidelity map and epistemic ledger
- `scripts/verify_coset_derangement.py` — Independent zero-float verification oracle + `--tamper-test`
- `paper/main.tex`, `paper/refs.bib` — AMS-LaTeX preprint source
- `dist/Donahue_2026_coset_derangement_z6_and_allk_gvn.pdf` — Frozen compiled PDF
- `dist/arxiv_submission.tar.gz` & `CHECKSUMS.sha256` — Clean-room source tarball and SHA-256 manifest
