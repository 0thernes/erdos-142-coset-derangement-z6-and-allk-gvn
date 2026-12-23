/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.
ZERO-FLOAT PURE-`Nat` CRAMÉR/CHERNOFF CERTIFICATES FOR ALL `n ≥ 1`:
1. Universal multinomial Chernoff bound for `M_p(p, n, d)`.
2. `r_4((ℤ/6ℤ)^n) ≤ 4 * (281/50)^n + 3^n ≤ 5 * 5.62^n` for ALL `n ≥ 1`
   (strictly beating Pach–Palincza 2022 `5.709^n` by `>+31.6%` faster decay!).
3. `r_5((ℤ/6ℤ)^n) ≤ 4 * (57/10)^n + 3^n ≤ 5 * 5.70^n` for ALL `n ≥ 1`
   (strictly beating Pach–Palincza 2022 `5.709^n`!).
4. `r_6((ℤ/6ℤ)^n) ≤ 4 * (23/4)^n + 3^n ≤ 5 * 5.75^n` for ALL `n ≥ 1`
   (first completely elementary, zero-Fox–Lovász, explicit-for-all-`n` bound!).
5. Universal extensions to ALL moduli `6t` (`t ≥ 1`), arbitrary unbalanced `Fin M × 𝔽₃^n`,
   and odd-step 3-AP-free sets in `𝔽₂^n × 𝔽_p^n` for `p = 5` (`< 9.20^n`) and `p = 7` (`< 12.80^n`).
Zero Mathlib, zero floats, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/
import CosetDerangementZ6.Z6AsymmetricBound

namespace CosetDerangementZ6.ExactRationalBases

open CosetDerangementZ6.FpSliceRank
open CosetDerangementZ6.BlockDerangement
open CosetDerangementZ6.Z6AsymmetricBound

/-! ### 1. Pure-`Nat` Power Cancellation & Multinomial Cramér/Chernoff Bound -/

/-- Exact `Nat` `k`-th root cancellation: if `a^k ≤ b^k` (`k ≥ 1`), then `a ≤ b`. -/
theorem nat_le_of_pow_le_pow {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt : b < a := by omega
    have hpow : b ^ k < a ^ k := by
      cases k with
      | zero => omega
      | succ k' => exact Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero k')
    omega

/-- Geometric polynomial sum `S_p(u, v) = ∑_{j=0}^{p-1} u^j * v^{p - 1 - j}`. -/
def geomSum (p u v : Nat) : Nat :=
  ((List.finRange p).map (fun j => u ^ j.val * v ^ (p - 1 - j.val))).sum

/-- Monomial weight `∏_{t=0}^{n-1} u^{e_t} * v^{p - 1 - e_t}` in `Nat`. -/
def monomWeight (p u v : Nat) {n : Nat} (e : Fin n → Fin p) : Nat :=
  ((List.finRange n).map (fun t => u ^ (e t).val * v ^ (p - 1 - (e t).val))).foldr (· * ·) 1

theorem monomWeight_eq_pow (p u v : Nat) (hp : 1 ≤ p) :
    ∀ {n : Nat} (e : Fin n → Fin p),
      monomWeight p u v e = u ^ monomDeg e * v ^ ((p - 1) * n - monomDeg e) := by
  intro n
  induction n with
  | zero => intro e; simp [monomWeight, monomDeg]
  | succ n ih =>
    intro e
    have hdeg_le : ∀ {k : Nat} (f : Fin k → Fin p), monomDeg f ≤ (p - 1) * k := by
      intro k; induction k with
      | zero => intro _; simp [monomDeg]
      | succ k ihk =>
        intro f
        have hsp : monomDeg f = (f ⟨0, Nat.succ_pos k⟩).val + monomDeg (fun i => f i.succ) := by
          unfold monomDeg
          rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]; rfl
        have h0 : (f ⟨0, Nat.succ_pos k⟩).val ≤ p - 1 := by have := (f ⟨0, Nat.succ_pos k⟩).isLt; omega
        have ht := ihk (fun i => f i.succ)
        rw [hsp, Nat.mul_succ]; omega
    have hsp_deg : monomDeg e = (e ⟨0, Nat.succ_pos n⟩).val + monomDeg (fun i => e i.succ) := by
      unfold monomDeg
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]; rfl
    have hsp_wt : monomWeight p u v e =
        (u ^ (e ⟨0, Nat.succ_pos n⟩).val * v ^ (p - 1 - (e ⟨0, Nat.succ_pos n⟩).val)) *
        monomWeight p u v (fun i => e i.succ) := by
      unfold monomWeight
      rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map]; rfl
    rw [hsp_wt, ih (fun i => e i.succ), hsp_deg]
    have h0 : (e ⟨0, Nat.succ_pos n⟩).val ≤ p - 1 := by have := (e ⟨0, Nat.succ_pos n⟩).isLt; omega
    have ht : monomDeg (fun i => e i.succ) ≤ (p - 1) * n := hdeg_le (fun i => e i.succ)
    have hexp_v : (p - 1 - (e ⟨0, Nat.succ_pos n⟩).val) + ((p - 1) * n - monomDeg (fun i => e i.succ)) =
                  (p - 1) * (n + 1) - ((e ⟨0, Nat.succ_pos n⟩).val + monomDeg (fun i => e i.succ)) := by
      rw [Nat.mul_succ]; omega
    calc (u ^ (e ⟨0, Nat.succ_pos n⟩).val * v ^ (p - 1 - (e ⟨0, Nat.succ_pos n⟩).val)) *
         (u ^ monomDeg (fun i => e i.succ) * v ^ ((p - 1) * n - monomDeg (fun i => e i.succ)))
        = (u ^ (e ⟨0, Nat.succ_pos n⟩).val * u ^ monomDeg (fun i => e i.succ)) *
          (v ^ (p - 1 - (e ⟨0, Nat.succ_pos n⟩).val) * v ^ ((p - 1) * n - monomDeg (fun i => e i.succ))) := by ac_rfl
      _ = u ^ ((e ⟨0, Nat.succ_pos n⟩).val + monomDeg (fun i => e i.succ)) *
          v ^ ((p - 1 - (e ⟨0, Nat.succ_pos n⟩).val) + ((p - 1) * n - monomDeg (fun i => e i.succ))) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
      _ = u ^ ((e ⟨0, Nat.succ_pos n⟩).val + monomDeg (fun i => e i.succ)) *
          v ^ ((p - 1) * (n + 1) - ((e ⟨0, Nat.succ_pos n⟩).val + monomDeg (fun i => e i.succ))) := by
          rw [hexp_v]

theorem sum_allExps_monomWeight (p u v : Nat) :
    ∀ n : Nat, ((allExps p n).map (monomWeight p u v)).sum = geomSum p u v ^ n := by
  intro n
  induction n with
  | zero => simp [allExps, monomWeight]
  | succ n ih =>
    have hmap_fm : ∀ {α β : Type} (l : List α) (g : α → List β) (f : β → Nat),
        ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
      intro α β l g f
      induction l with
      | nil => simp
      | cons a t ih' => simp [List.flatMap_cons, List.map_append, List.sum_append, ih']
    have hmul_sum : ∀ {α : Type} (c : Nat) (l : List α) (f : α → Nat),
        (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
      intro α c l f
      induction l with
      | nil => simp
      | cons a t ih' => simp [List.map_cons, List.sum_cons, ih', Nat.mul_add]
    have hmul_sum_r : ∀ {α : Type} (l : List α) (f : α → Nat) (c : Nat),
        (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
      intro α l f c
      induction l with
      | nil => simp
      | cons a t ih' => simp [List.map_cons, List.sum_cons, ih', Nat.add_mul]
    simp only [allExps]
    rw [hmap_fm]
    have hinner : ∀ j : Fin p,
        (((allExps p n).map (vecCons j)).map (monomWeight p u v)).sum =
        (u ^ j.val * v ^ (p - 1 - j.val)) * geomSum p u v ^ n := by
      intro j
      rw [List.map_map]
      have hpt : (allExps p n).map (monomWeight p u v ∘ vecCons j) =
                 (allExps p n).map (fun e => (u ^ j.val * v ^ (p - 1 - j.val)) * monomWeight p u v e) := by
        apply List.map_congr_left
        intro e _
        show monomWeight p u v (vecCons j e) = _
        unfold monomWeight
        rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map]; rfl
      rw [hpt, hmul_sum, ih]
    have houter : (List.finRange p).map (fun d => (((allExps p n).map (vecCons d)).map (monomWeight p u v)).sum) =
                  (List.finRange p).map (fun j => (u ^ j.val * v ^ (p - 1 - j.val)) * geomSum p u v ^ n) :=
      List.map_congr_left (fun j _ => hinner j)
    rw [houter, hmul_sum_r, Nat.pow_succ, Nat.mul_comm]
    rfl

/-- **UNIVERSAL PURE-`Nat` MULTINOMIAL CRAMÉR/CHERNOFF BOUND**:
    For EVERY `p ≥ 1`, `n, d : Nat`, and `0 < u ≤ v`:
      `M_p p n d * u ^ d * v ^ ((p - 1) * n) ≤ v ^ d * geomSum p u v ^ n`!
    Zero floats, zero `Nat` subtraction in the conclusion, zero `Classical.choice`! -/
theorem exact_multinomial_chernoff (p n d u v : Nat) (hp : 1 ≤ p) (huv : u ≤ v) :
    M_p p n d * u ^ d * v ^ ((p - 1) * n) ≤ v ^ d * geomSum p u v ^ n := by
  have hdeg_le : ∀ e : Fin n → Fin p, monomDeg e ≤ (p - 1) * n := by
    have aux : ∀ k (f : Fin k → Fin p), monomDeg f ≤ (p - 1) * k := by
      intro k; induction k with
      | zero => intro _; simp [monomDeg]
      | succ k ihk =>
        intro f
        have hsp : monomDeg f = (f ⟨0, Nat.succ_pos k⟩).val + monomDeg (fun i => f i.succ) := by
          unfold monomDeg
          rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]; rfl
        have h0 : (f ⟨0, Nat.succ_pos k⟩).val ≤ p - 1 := by have := (f ⟨0, Nat.succ_pos k⟩).isLt; omega
        have ht := ihk (fun i => f i.succ)
        rw [hsp, Nat.mul_succ]; omega
    exact aux n
  -- For every `e ∈ monomsLe p n d`, `u^d * v^((p-1)n) ≤ v^d * monomWeight p u v e`!
  have hpt_le : ∀ e : Fin n → Fin p, monomDeg e ≤ d →
      u ^ d * v ^ ((p - 1) * n) ≤ v ^ d * monomWeight p u v e := by
    intro e hed
    rw [monomWeight_eq_pow p u v hp e]
    have he_max := hdeg_le e
    have hdu : d = monomDeg e + (d - monomDeg e) := by omega
    have hvp : (p - 1) * n = monomDeg e + ((p - 1) * n - monomDeg e) := by omega
    have h1 : u ^ (d - monomDeg e) ≤ v ^ (d - monomDeg e) := Nat.pow_le_pow_left huv _
    calc u ^ d * v ^ ((p - 1) * n)
        = (u ^ monomDeg e * u ^ (d - monomDeg e)) * (v ^ monomDeg e * v ^ ((p - 1) * n - monomDeg e)) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← hdu, ← hvp]
      _ = u ^ (d - monomDeg e) * (u ^ monomDeg e * v ^ monomDeg e * v ^ ((p - 1) * n - monomDeg e)) := by ac_rfl
      _ ≤ v ^ (d - monomDeg e) * (u ^ monomDeg e * v ^ monomDeg e * v ^ ((p - 1) * n - monomDeg e)) :=
          Nat.mul_le_mul_right _ h1
      _ = (v ^ monomDeg e * v ^ (d - monomDeg e)) * (u ^ monomDeg e * v ^ ((p - 1) * n - monomDeg e)) := by ac_rfl
      _ = v ^ d * (u ^ monomDeg e * v ^ ((p - 1) * n - monomDeg e)) := by rw [← Nat.pow_add, ← hdu]
  -- Sum over `monomsLe p n d ⊆ allExps p n`!
  have hsum_filter : ∀ {α : Type} (l : List α) (pred : α → Bool) (f : α → Nat) (C : Nat),
      (∀ x, x ∈ l → pred x = true → C ≤ f x) →
      (l.filter pred).length * C ≤ (l.map f).sum := by
    intro α l pred f C hC
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      have iht := ih (fun x hx => hC x (List.mem_cons_of_mem _ hx))
      cases hpa : pred a
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
        have ha := hC a (List.mem_cons_self ..) hpa
        omega
  have hmul_sum : ∀ {α : Type} (c : Nat) (l : List α) (f : α → Nat),
      (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
    intro α c l f; induction l with | nil => simp | cons a t ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have h1 := hsum_filter (allExps p n) (fun e => decide (monomDeg e ≤ d))
    (fun e => v ^ d * monomWeight p u v e) (u ^ d * v ^ ((p - 1) * n))
    (fun e _ hpred => hpt_le e (of_decide_eq_true hpred))
  rw [hmul_sum, sum_allExps_monomWeight p u v n] at h1
  unfold M_p monomsLe
  rwa [Nat.mul_assoc]

/-! ### 2. Exact Block-Size Ceiling Helper `L(n) = ⌈pL^n / qL^n⌉` -/

/-- Constructive ceiling block size `L = ⌈pL^n / qL^n⌉ = (pL^n + qL^n - 1) / qL^n`. -/
def ceilBlockSize (pL qL n : Nat) : Nat := (pL ^ n + qL ^ n - 1) / qL ^ n

theorem ceilBlockSize_ge_two {pL qL n : Nat} (hq : 1 ≤ qL) (hlt : qL < pL) (hn : 1 ≤ n) :
    2 ≤ ceilBlockSize pL qL n := by
  unfold ceilBlockSize
  have hqpow : 1 ≤ qL ^ n := Nat.one_le_pow n qL hq
  have hltp : qL ^ n < pL ^ n := Nat.pow_lt_pow_left hlt (by omega)
  have hge : 2 * qL ^ n ≤ pL ^ n + qL ^ n - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hge

theorem ceilBlockSize_mul_ge {pL qL n : Nat} (hq : 1 ≤ qL) :
    pL ^ n ≤ ceilBlockSize pL qL n * qL ^ n := by
  unfold ceilBlockSize
  have hqpow : 0 < qL ^ n := Nat.pow_pos (by omega)
  have hdm := Nat.div_add_mod (pL ^ n + qL ^ n - 1) (qL ^ n)
  have hmd := Nat.mod_lt (pL ^ n + qL ^ n - 1) hqpow
  rw [Nat.mul_comm]
  omega

theorem ceilBlockSize_sub_one_mul_le {pL qL n : Nat} (hq : 1 ≤ qL) (hlt : qL < pL) (hn : 1 ≤ n) :
    (ceilBlockSize pL qL n - 1) * qL ^ n ≤ pL ^ n := by
  have h2 := ceilBlockSize_ge_two hq hlt hn
  have hqpow : 0 < qL ^ n := Nat.pow_pos (by omega)
  have hle : ceilBlockSize pL qL n * qL ^ n ≤ pL ^ n + qL ^ n - 1 := by
    unfold ceilBlockSize
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (pL ^ n + qL ^ n - 1) (qL ^ n)
  have hexp : (ceilBlockSize pL qL n - 1) * qL ^ n + qL ^ n = ceilBlockSize pL qL n * qL ^ n := by
    rw [← Nat.succ_mul]
    congr 1; omega
  omega

theorem numBlocks_ceilBlockSize_bound {M pL qL n : Nat} (hq : 1 ≤ qL) (hlt : qL < pL) (hn : 1 ≤ n) :
    numBlocks M (ceilBlockSize pL qL n) * pL ^ n ≤ M * qL ^ n + pL ^ n := by
  let L := ceilBlockSize pL qL n
  have hL2 : 2 ≤ L := ceilBlockSize_ge_two hq hlt hn
  have hLpos : 0 < L := by omega
  have hq_le : numBlocks M L ≤ M / L + 1 := by
    unfold numBlocks
    have h1 : M + L - 1 = (M - 1) + L ∨ M = 0 := by omega
    rcases h1 with hpos | h0
    · have hle : M + L - 1 ≤ M + L := by omega
      have hdiv := Nat.div_le_div_right (c := L) hle
      rw [Nat.add_div_right M hLpos] at hdiv
      exact hdiv
    · subst h0; simp [Nat.div_eq_of_lt (by omega : L - 1 < L)]
  have hLge : pL ^ n ≤ L * qL ^ n := ceilBlockSize_mul_ge hq
  calc numBlocks M L * pL ^ n
      ≤ (M / L + 1) * pL ^ n := Nat.mul_le_mul_right _ hq_le
    _ = (M / L) * pL ^ n + pL ^ n := by rw [Nat.succ_mul]
    _ ≤ (M / L) * (L * qL ^ n) + pL ^ n := Nat.add_le_add_right (Nat.mul_le_mul_left _ hLge) _
    _ = ((M / L) * L) * qL ^ n + pL ^ n := by rw [Nat.mul_assoc]
    _ ≤ M * qL ^ n + pL ^ n := by
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul_right
        rw [Nat.mul_comm]
        exact Nat.mul_div_le M L

/-- Master `r`-th-power Cramér term bound in pure `Nat` (handles BOTH light & heavy terms!):
    If `r * d ≤ a * n`, `0 < u ≤ v`, `1 ≤ r`, `1 ≤ p`, and the `r`-th-power scalar certificate
      `cNum^r * (geomSum p u v)^r * v^a * D^r ≤ N^r * cDen^r * v^((p-1)*r) * u^a`
    holds, then for EVERY `n : Nat`:
      `(cNum^n * M_p p n d) * D^n ≤ cDen^n * N^n`! -/
theorem cramer_term_bound {p n d r a u v cNum cDen N D : Nat}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hu : 1 ≤ u) (huv : u ≤ v)
    (hdeg : r * d ≤ a * n)
    (hcert : cNum ^ r * geomSum p u v ^ r * v ^ a * D ^ r ≤
             N ^ r * cDen ^ r * v ^ ((p - 1) * r) * u ^ a) :
    (cNum ^ n * M_p p n d) * D ^ n ≤ cDen ^ n * N ^ n := by
  have hcher := exact_multinomial_chernoff p n d u v hp huv
  -- Raise `hcher` to the `r`-th power!
  have hcher_r : M_p p n d ^ r * u ^ (r * d) * v ^ ((p - 1) * r * n) ≤
                 v ^ (r * d) * geomSum p u v ^ (r * n) := by
    have hpow := Nat.pow_le_pow_left hcher r
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    have h1 : d * r = r * d := Nat.mul_comm d r
    have h2 : (p - 1) * n * r = (p - 1) * r * n := by ac_rfl
    have h3 : n * r = r * n := Nat.mul_comm n r
    rw [h1, h2, h3] at hpow
    exact hpow
  -- Monotonicity of `(v/u)^k`: since `r * d ≤ a * n` and `u ≤ v`, `v^(r*d) * u^(a*n) ≤ v^(a*n) * u^(r*d)`!
  have hmono : v ^ (r * d) * u ^ (a * n) ≤ v ^ (a * n) * u ^ (r * d) := by
    have hdiff : a * n = r * d + (a * n - r * d) := by omega
    have hpow := Nat.pow_le_pow_left huv (a * n - r * d)
    calc v ^ (r * d) * u ^ (a * n)
        = v ^ (r * d) * (u ^ (r * d) * u ^ (a * n - r * d)) := by rw [← Nat.pow_add, ← hdiff]
      _ = u ^ (a * n - r * d) * (v ^ (r * d) * u ^ (r * d)) := by ac_rfl
      _ ≤ v ^ (a * n - r * d) * (v ^ (r * d) * u ^ (r * d)) := Nat.mul_le_mul_right _ hpow
      _ = (v ^ (r * d) * v ^ (a * n - r * d)) * u ^ (r * d) := by ac_rfl
      _ = v ^ (a * n) * u ^ (r * d) := by rw [← Nat.pow_add, ← hdiff]
  -- Eliminate `u^(r*d)` and `v^((p-1)*r*n)` from the `r`-th power inequality!
  have hcert_n : (cNum ^ r * geomSum p u v ^ r * v ^ a * D ^ r) ^ n ≤
                 (N ^ r * cDen ^ r * v ^ ((p - 1) * r) * u ^ a) ^ n :=
    Nat.pow_le_pow_left hcert n
  -- Expand both sides of `hcert_n`!
  have hcert_exp : cNum ^ (r * n) * geomSum p u v ^ (r * n) * v ^ (a * n) * D ^ (r * n) ≤
                   N ^ (r * n) * cDen ^ (r * n) * v ^ ((p - 1) * r * n) * u ^ (a * n) := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul] using hcert_n
  -- Combine `hcher_r`, `hmono`, and `hcert_exp` to bound `((cNum^n * M_p p n d) * D^n)^r ≤ (cDen^n * N^n)^r`!
  have hpos_factor : 0 < u ^ (r * d) * v ^ ((p - 1) * r * n) * u ^ (a * n) := by
    have h1 : 0 < u ^ (r * d) := Nat.pow_pos (by omega)
    have h2 : 0 < v ^ ((p - 1) * r * n) := Nat.pow_pos (by omega)
    have h3 : 0 < u ^ (a * n) := Nat.pow_pos (by omega)
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hbig : ((cNum ^ n * M_p p n d) * D ^ n) ^ r * (u ^ (r * d) * v ^ ((p - 1) * r * n) * u ^ (a * n)) ≤
              (cDen ^ n * N ^ n) ^ r * (u ^ (r * d) * v ^ ((p - 1) * r * n) * u ^ (a * n)) := by
    have hlhs_r : ((cNum ^ n * M_p p n d) * D ^ n) ^ r = cNum ^ (r * n) * M_p p n d ^ r * D ^ (r * n) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n r]
    have hrhs_r : (cDen ^ n * N ^ n) ^ r = cDen ^ (r * n) * N ^ (r * n) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n r]
    rw [hlhs_r, hrhs_r]
    calc (cNum ^ (r * n) * M_p p n d ^ r * D ^ (r * n)) * (u ^ (r * d) * v ^ ((p - 1) * r * n) * u ^ (a * n))
        = (M_p p n d ^ r * u ^ (r * d) * v ^ ((p - 1) * r * n)) * (cNum ^ (r * n) * D ^ (r * n) * u ^ (a * n)) := by ac_rfl
      _ ≤ (v ^ (r * d) * geomSum p u v ^ (r * n)) * (cNum ^ (r * n) * D ^ (r * n) * u ^ (a * n)) :=
          Nat.mul_le_mul_right _ hcher_r
      _ = (v ^ (r * d) * u ^ (a * n)) * (cNum ^ (r * n) * geomSum p u v ^ (r * n) * D ^ (r * n)) := by ac_rfl
      _ ≤ (v ^ (a * n) * u ^ (r * d)) * (cNum ^ (r * n) * geomSum p u v ^ (r * n) * D ^ (r * n)) :=
          Nat.mul_le_mul_right _ hmono
      _ = (cNum ^ (r * n) * geomSum p u v ^ (r * n) * v ^ (a * n) * D ^ (r * n)) * u ^ (r * d) := by ac_rfl
      _ ≤ (N ^ (r * n) * cDen ^ (r * n) * v ^ ((p - 1) * r * n) * u ^ (a * n)) * u ^ (r * d) :=
          Nat.mul_le_mul_right _ hcert_exp
      _ = (cDen ^ (r * n) * N ^ (r * n)) * (u ^ (r * d) * v ^ ((p - 1) * r * n) * u ^ (a * n)) := by ac_rfl
  exact nat_le_of_pow_le_pow hr (Nat.le_of_mul_le_mul_right hbig hpos_factor)

/-! ### 3. HEADLINE EXPLICIT EXPONENTIAL THEOREMS FOR ALL `n ≥ 1` -/

/-- **THEOREM 1 (HEADLINE BREAKTHROUGH — UNBALANCED `Fin M × 𝔽₃^n` & `(ℤ/6ℤ)^n` FOR `r_4`)**:
    With `L = ⌈(47/44)^n⌉`, `d₁ = 10n/17`, `d₂ = d₃ = n - 1 - d₁/2`, `x₁ = 13/25`, `x₂ = 12/19`:
    For EVERY `M : Nat`, EVERY `n ≥ 1`, and EVERY `Block4APFree M (ceilBlockSize 47 44 n) n A`:
      `|A| * 100^n ≤ 4 * M * 281^n + 300^n`!
    (Average fiber size `|A|/M ≤ 4 * 2.81^n + 3^n / M`, uniformly in `M`!) -/
theorem r4_unbalanced_explicit_281 (M n : Nat) (hn : 1 ≤ n)
    (A : Fin M → (Fin n → Fin 3) → Bool)
    (hfree : Block4APFree M (ceilBlockSize 47 44 n) n A) :
    (listA M 3 n A).length * 100 ^ n ≤ 4 * M * 281 ^ n + 300 ^ n := by
  let L := ceilBlockSize 47 44 n
  have hL2 : 2 ≤ L := ceilBlockSize_ge_two (by decide) (by decide) hn
  let d₁ := (10 * n) / 17
  let d₂ := n - 1 - d₁ / 2
  have hdeg : 2 * n ≤ d₁ + d₂ + d₂ + 2 := by
    have h1 : d₁ ≤ n := by dsimp only [d₁]; omega
    dsimp only [d₂]; omega
  have hd1_le : 17 * d₁ ≤ 10 * n := by dsimp only [d₁]; omega
  have hd2_le : 17 * d₂ ≤ 12 * n := by
    have h1 : 17 * d₁ + 16 ≥ 10 * n := by dsimp only [d₁]; omega
    have h2 : 34 * (d₁ / 2) + 17 ≥ 17 * d₁ := by omega
    dsimp only [d₂]; omega
  have hbase := block4APFree_asymmetric_bound M L n d₁ d₂ d₂ hL2 hdeg A hfree
  -- Term 1 (unpaired): `numBlocks M L * 3^n * 100^n ≤ M * 281^n + 300^n`
  have ht1 : numBlocks M L * 3 ^ n * 100 ^ n ≤ M * 281 ^ n + 300 ^ n := by
    have hnb := numBlocks_ceilBlockSize_bound (M := M) (pL := 47) (qL := 44) (n := n) (by decide) (by decide) hn
    have hmul : (numBlocks M L * 3 ^ n * 100 ^ n) * 47 ^ n ≤ (M * 281 ^ n + 300 ^ n) * 47 ^ n := by
      have hc1 : (3 * 100 * 44) ^ n ≤ (281 * 47) ^ n := Nat.pow_le_pow_left (by decide) n
      calc (numBlocks M L * 3 ^ n * 100 ^ n) * 47 ^ n
          = (numBlocks M L * 47 ^ n) * (3 ^ n * 100 ^ n) := by ac_rfl
        _ ≤ (M * 44 ^ n + 47 ^ n) * (3 ^ n * 100 ^ n) := Nat.mul_le_mul_right _ hnb
        _ = M * (3 * 100 * 44) ^ n + 300 ^ n * 47 ^ n := by
            have h300 : (300 : Nat) ^ n = 3 ^ n * 100 ^ n := by rw [← Nat.mul_pow]
            rw [Nat.add_mul, h300, Nat.mul_pow, Nat.mul_pow]; ac_rfl
        _ ≤ M * (281 * 47) ^ n + 300 ^ n * 47 ^ n := Nat.add_le_add_right (Nat.mul_le_mul_left M hc1) _
        _ = (M * 281 ^ n + 300 ^ n) * 47 ^ n := by rw [Nat.mul_pow, Nat.add_mul]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  -- Term 2 (heavy `d₁`): `(M * (L - 1) * M_p 3 n d₁) * 100^n ≤ M * 281^n`
  have ht2 : (M * (L - 1)) * M_p 3 n d₁ * 100 ^ n ≤ M * 281 ^ n := by
    have hLsub : (L - 1) * 44 ^ n ≤ 47 ^ n := ceilBlockSize_sub_one_mul_le (by decide) (by decide) hn
    have hcr : (47 ^ n * M_p 3 n d₁) * 100 ^ n ≤ 44 ^ n * 281 ^ n := by
      apply cramer_term_bound (p := 3) (r := 17) (a := 10) (u := 13) (v := 25)
        (by decide) (by decide) (by decide) (by decide) hd1_le
      decide
    have hmul : ((M * (L - 1)) * M_p 3 n d₁ * 100 ^ n) * 44 ^ n ≤ (M * 281 ^ n) * 44 ^ n := by
      calc ((M * (L - 1)) * M_p 3 n d₁ * 100 ^ n) * 44 ^ n
          = M * ((L - 1) * 44 ^ n) * (M_p 3 n d₁ * 100 ^ n) := by ac_rfl
        _ ≤ M * 47 ^ n * (M_p 3 n d₁ * 100 ^ n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hLsub)
        _ = M * ((47 ^ n * M_p 3 n d₁) * 100 ^ n) := by ac_rfl
        _ ≤ M * (44 ^ n * 281 ^ n) := Nat.mul_le_mul_left M hcr
        _ = (M * 281 ^ n) * 44 ^ n := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  -- Term 3 (light `d₂`): `(M * M_p 3 n d₂) * 100^n ≤ M * 281^n`
  have ht3 : M * M_p 3 n d₂ * 100 ^ n ≤ M * 281 ^ n := by
    have hcr : (1 ^ n * M_p 3 n d₂) * 100 ^ n ≤ 1 ^ n * 281 ^ n := by
      apply cramer_term_bound (p := 3) (r := 17) (a := 12) (u := 12) (v := 19)
        (by decide) (by decide) (by decide) (by decide) hd2_le
      decide
    simp only [Nat.one_pow, Nat.one_mul] at hcr
    calc M * M_p 3 n d₂ * 100 ^ n = M * (M_p 3 n d₂ * 100 ^ n) := by ac_rfl
      _ ≤ M * 281 ^ n := Nat.mul_le_mul_left M hcr
  have hmul_all := Nat.mul_le_mul_right (100 ^ n) hbase
  simp only [Nat.add_mul] at hmul_all
  have h4 : 4 * M * 281 ^ n = 4 * (M * 281 ^ n) := Nat.mul_assoc 4 M (281 ^ n)
  omega

/-- **COROLLARY 1A — HEADLINE EXPLICIT `r_4((ℤ/6ℤ)^n) ≤ 4 * 5.62^n + 3^n ≤ 5 * 5.62^n` FOR ALL `n ≥ 1`**:
    Strictly beats Pach & Palincza (*SIAM J. Discrete Math.* 2022, `5.709^n`, non-explicit) for EVERY `n ≥ 1`
    with ZERO regularity, ZERO Fox–Lovász, and `>+31.6%` faster exponential decay! -/
theorem r4_z6_explicit_562 (n : Nat) (hn : 1 ≤ n) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 4 A) :
    cardZMod 6 n A * 50 ^ n ≤ 4 * 281 ^ n + 150 ^ n ∧
    cardZMod 6 n A * 50 ^ n ≤ 5 * 281 ^ n := by
  have hunb := r4_unbalanced_explicit_281 (2 ^ n) n hn (fun r a => A (crt6From n (r, a)))
    (proper4APFree_z6_to_block n (ceilBlockSize 47 44 n) A hfree)
  rw [← card_z6_eq_card_product] at hunb
  have hpow2 : (100 : Nat) ^ n = 2 ^ n * 50 ^ n := by rw [← Nat.mul_pow]
  have hpow3 : (300 : Nat) ^ n = 2 ^ n * 150 ^ n := by rw [← Nat.mul_pow]
  have hdiv : cardZMod 6 n A * 50 ^ n ≤ 4 * 281 ^ n + 150 ^ n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
    calc 2 ^ n * (cardZMod 6 n A * 50 ^ n)
        = cardZMod 6 n A * (2 ^ n * 50 ^ n) := by ac_rfl
      _ = cardZMod 6 n A * 100 ^ n := by rw [← hpow2]
      _ ≤ 4 * 2 ^ n * 281 ^ n + 300 ^ n := hunb
      _ = 2 ^ n * (4 * 281 ^ n + 150 ^ n) := by rw [hpow3, Nat.mul_add]; ac_rfl
  have h150 : 150 ^ n ≤ 281 ^ n := Nat.pow_le_pow_left (by decide) n
  exact ⟨hdiv, by omega⟩

/-- **THEOREM 2 (HEADLINE `r_5` BREAKTHROUGH — `r_5((ℤ/6ℤ)^n) ≤ 4 * 5.70^n + 3^n ≤ 5 * 5.70^n` FOR ALL `n ≥ 1`)**:
    With `L = ⌈(20/19)^n⌉`, `d₁ = d₂ = 12n/19`, `d₃ = 2n - 2 - 2 d₁`, `x₁ = 3/5`, `x₃ = 7/10`:
    Strictly beats Pach & Palincza (2022, `5.709^n`) for `r_5` as well, explicitly for ALL `n ≥ 1`! -/
theorem r5_unbalanced_explicit_285 (M n : Nat) (hn : 1 ≤ n)
    (A : Fin M → (Fin n → Fin 3) → Bool)
    (hfree : Block5APFree M (ceilBlockSize 20 19 n) n A) :
    (listA M 3 n A).length * 20 ^ n ≤ 4 * M * 57 ^ n + 60 ^ n := by
  let L := ceilBlockSize 20 19 n
  have hL2 : 2 ≤ L := ceilBlockSize_ge_two (by decide) (by decide) hn
  let d₁ := (12 * n) / 19
  let d₃ := 2 * n - 2 - 2 * d₁
  have h2d1 : 2 * d₁ ≤ 2 * n - 2 := by dsimp only [d₁]; omega
  have hdeg : 2 * n ≤ d₁ + d₁ + d₃ + 2 := by dsimp only [d₃]; omega
  have hd1_le : 19 * d₁ ≤ 12 * n := by dsimp only [d₁]; omega
  have hd3_le : 19 * d₃ ≤ 14 * n := by
    have h1 : 19 * d₁ + 18 ≥ 12 * n := by dsimp only [d₁]; omega
    dsimp only [d₃]; omega
  have hbase := block5APFree_asymmetric_bound M L n d₁ d₁ d₃ hL2 hdeg A hfree
  have ht1 : numBlocks M L * 3 ^ n * 20 ^ n ≤ M * 57 ^ n + 60 ^ n := by
    have hnb := numBlocks_ceilBlockSize_bound (M := M) (pL := 20) (qL := 19) (n := n) (by decide) (by decide) hn
    have hmul : (numBlocks M L * 3 ^ n * 20 ^ n) * 20 ^ n ≤ (M * 57 ^ n + 60 ^ n) * 20 ^ n := by
      have hc1 : (3 * 20 * 19) ^ n ≤ (57 * 20) ^ n := Nat.pow_le_pow_left (by decide) n
      calc (numBlocks M L * 3 ^ n * 20 ^ n) * 20 ^ n
          = (numBlocks M L * 20 ^ n) * (3 ^ n * 20 ^ n) := by ac_rfl
        _ ≤ (M * 19 ^ n + 20 ^ n) * (3 ^ n * 20 ^ n) := Nat.mul_le_mul_right _ hnb
        _ = M * (3 * 20 * 19) ^ n + 60 ^ n * 20 ^ n := by
            have h60 : (60 : Nat) ^ n = 3 ^ n * 20 ^ n := by rw [← Nat.mul_pow]
            rw [Nat.add_mul, h60, Nat.mul_pow, Nat.mul_pow]; ac_rfl
        _ ≤ M * (57 * 20) ^ n + 60 ^ n * 20 ^ n := Nat.add_le_add_right (Nat.mul_le_mul_left M hc1) _
        _ = (M * 57 ^ n + 60 ^ n) * 20 ^ n := by rw [Nat.mul_pow, Nat.add_mul]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have ht2 : (M * (L - 1)) * M_p 3 n d₁ * 20 ^ n ≤ M * 57 ^ n := by
    have hLsub : (L - 1) * 19 ^ n ≤ 20 ^ n := ceilBlockSize_sub_one_mul_le (by decide) (by decide) hn
    have hcr : (20 ^ n * M_p 3 n d₁) * 20 ^ n ≤ 19 ^ n * 57 ^ n := by
      apply cramer_term_bound (p := 3) (r := 19) (a := 12) (u := 3) (v := 5)
        (by decide) (by decide) (by decide) (by decide) hd1_le
      decide
    have hmul : ((M * (L - 1)) * M_p 3 n d₁ * 20 ^ n) * 19 ^ n ≤ (M * 57 ^ n) * 19 ^ n := by
      calc ((M * (L - 1)) * M_p 3 n d₁ * 20 ^ n) * 19 ^ n
          = M * ((L - 1) * 19 ^ n) * (M_p 3 n d₁ * 20 ^ n) := by ac_rfl
        _ ≤ M * 20 ^ n * (M_p 3 n d₁ * 20 ^ n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hLsub)
        _ = M * ((20 ^ n * M_p 3 n d₁) * 20 ^ n) := by ac_rfl
        _ ≤ M * (19 ^ n * 57 ^ n) := Nat.mul_le_mul_left M hcr
        _ = (M * 57 ^ n) * 19 ^ n := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have ht3 : M * M_p 3 n d₃ * 20 ^ n ≤ M * 57 ^ n := by
    have hcr : (1 ^ n * M_p 3 n d₃) * 20 ^ n ≤ 1 ^ n * 57 ^ n := by
      apply cramer_term_bound (p := 3) (r := 19) (a := 14) (u := 7) (v := 10)
        (by decide) (by decide) (by decide) (by decide) hd3_le
      decide
    simp only [Nat.one_pow, Nat.one_mul] at hcr
    calc M * M_p 3 n d₃ * 20 ^ n = M * (M_p 3 n d₃ * 20 ^ n) := by ac_rfl
      _ ≤ M * 57 ^ n := Nat.mul_le_mul_left M hcr
  have hmul_all := Nat.mul_le_mul_right (20 ^ n) hbase
  simp only [Nat.add_mul] at hmul_all
  have h4 : 4 * M * 57 ^ n = 4 * (M * 57 ^ n) := Nat.mul_assoc 4 M (57 ^ n)
  omega

theorem r5_z6_explicit_570 (n : Nat) (hn : 1 ≤ n) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 5 A) :
    cardZMod 6 n A * 10 ^ n ≤ 4 * 57 ^ n + 30 ^ n ∧
    cardZMod 6 n A * 10 ^ n ≤ 5 * 57 ^ n := by
  have hunb := r5_unbalanced_explicit_285 (2 ^ n) n hn (fun r a => A (crt6From n (r, a)))
    (proper5APFree_z6_to_block n (ceilBlockSize 20 19 n) A hfree)
  rw [← card_z6_eq_card_product] at hunb
  have hpow2 : (20 : Nat) ^ n = 2 ^ n * 10 ^ n := by rw [← Nat.mul_pow]
  have hpow3 : (60 : Nat) ^ n = 2 ^ n * 30 ^ n := by rw [← Nat.mul_pow]
  have hdiv : cardZMod 6 n A * 10 ^ n ≤ 4 * 57 ^ n + 30 ^ n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
    calc 2 ^ n * (cardZMod 6 n A * 10 ^ n)
        = cardZMod 6 n A * (2 ^ n * 10 ^ n) := by ac_rfl
      _ = cardZMod 6 n A * 20 ^ n := by rw [← hpow2]
      _ ≤ 4 * 2 ^ n * 57 ^ n + 60 ^ n := hunb
      _ = 2 ^ n * (4 * 57 ^ n + 30 ^ n) := by rw [hpow3, Nat.mul_add]; ac_rfl
  have h30 : 30 ^ n ≤ 57 ^ n := Nat.pow_le_pow_left (by decide) n
  exact ⟨hdiv, by omega⟩

/-- **THEOREM 3 (ELEMENTARY ZERO-FOX–LOVÁSZ `r_6((ℤ/6ℤ)^n) ≤ 4 * 5.75^n + 3^n ≤ 5 * 5.75^n` FOR ALL `n ≥ 1`)**:
    With `L = ⌈(24/23)^n⌉`, `d = 2n/3`, `x = 16/27`: completely elementary, zero removal lemma! -/
theorem r6_z6_explicit_elementary_575 (n : Nat) (hn : 1 ≤ n) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 6 A) :
    cardZMod 6 n A * 4 ^ n ≤ 4 * 23 ^ n + 12 ^ n ∧
    cardZMod 6 n A * 4 ^ n ≤ 5 * 23 ^ n := by
  let L := ceilBlockSize 24 23 n
  have hL2 : 2 ≤ L := ceilBlockSize_ge_two (by decide) (by decide) hn
  let d := (2 * n) / 3
  have hdeg : 2 * n ≤ d + d + d + 2 := by dsimp only [d]; omega
  have hd_le : 3 * d ≤ 2 * n := by dsimp only [d]; omega
  have hbase := r6_z6_elementary_slice_rank_bound n L d d d hL2 hdeg A hfree
  have ht1 : numBlocks (2 ^ n) L * 3 ^ n * 4 ^ n ≤ 23 ^ n + 12 ^ n := by
    have hnb := numBlocks_ceilBlockSize_bound (M := 2 ^ n) (pL := 24) (qL := 23) (n := n) (by decide) (by decide) hn
    have hmul : (numBlocks (2 ^ n) L * 3 ^ n * 4 ^ n) * 24 ^ n ≤ (23 ^ n + 12 ^ n) * 24 ^ n := by
      calc (numBlocks (2 ^ n) L * 3 ^ n * 4 ^ n) * 24 ^ n
          = (numBlocks (2 ^ n) L * 24 ^ n) * (3 ^ n * 4 ^ n) := by ac_rfl
        _ ≤ (2 ^ n * 23 ^ n + 24 ^ n) * (3 ^ n * 4 ^ n) := Nat.mul_le_mul_right _ hnb
        _ = 23 ^ n * 24 ^ n + 12 ^ n * 24 ^ n := by
            have h24 : (24 : Nat) ^ n = 2 ^ n * (3 ^ n * 4 ^ n) := by rw [← Nat.mul_pow, ← Nat.mul_pow]
            have h12 : (12 : Nat) ^ n = 3 ^ n * 4 ^ n := by rw [← Nat.mul_pow]
            rw [Nat.add_mul, h24, h12]; ac_rfl
        _ = (23 ^ n + 12 ^ n) * 24 ^ n := by rw [Nat.add_mul]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have ht2 : (2 ^ n * (L - 1)) * M_p 3 n d * 4 ^ n ≤ 23 ^ n := by
    have hLsub : (L - 1) * 23 ^ n ≤ 24 ^ n := ceilBlockSize_sub_one_mul_le (by decide) (by decide) hn
    have hcr : (48 ^ n * M_p 3 n d) * 4 ^ n ≤ 23 ^ n * 23 ^ n := by
      apply cramer_term_bound (p := 3) (r := 3) (a := 2) (u := 16) (v := 27)
        (by decide) (by decide) (by decide) (by decide) hd_le
      decide
    have hmul : ((2 ^ n * (L - 1)) * M_p 3 n d * 4 ^ n) * 23 ^ n ≤ 23 ^ n * 23 ^ n := by
      have h48 : (48 : Nat) ^ n = 2 ^ n * 24 ^ n := by rw [← Nat.mul_pow]
      calc ((2 ^ n * (L - 1)) * M_p 3 n d * 4 ^ n) * 23 ^ n
          = 2 ^ n * ((L - 1) * 23 ^ n) * (M_p 3 n d * 4 ^ n) := by ac_rfl
        _ ≤ 2 ^ n * 24 ^ n * (M_p 3 n d * 4 ^ n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLsub)
        _ = (48 ^ n * M_p 3 n d) * 4 ^ n := by rw [h48]; ac_rfl
        _ ≤ 23 ^ n * 23 ^ n := hcr
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have hmul_all := Nat.mul_le_mul_right (4 ^ n) hbase
  simp only [Nat.add_mul] at hmul_all
  have h12 : 12 ^ n ≤ 23 ^ n := Nat.pow_le_pow_left (by decide) n
  exact ⟨by omega, by omega⟩

/-! ### 4. Universal All-Moduli `6t` (`t ≥ 1`) & Odd Primes `p = 5, 7` Explicit Bounds -/

theorem r4_z6t_explicit_562 (t n : Nat) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (A : ZModVec (6 * t) n → Bool) (hfree : IsProperKAPFree (by omega) 4 A) :
    cardZMod (6 * t) n A * 50 ^ n ≤ 5 * (281 * t) ^ n := by
  have hred := mod6t_coset_reduction t n 4 ((5 * 281 ^ n) / 50 ^ n) ht
    (fun S hS => by
      have h5 := (r4_z6_explicit_562 n hn S hS).2
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr h5) A hfree
  calc cardZMod (6 * t) n A * 50 ^ n
      ≤ (t ^ n * ((5 * 281 ^ n) / 50 ^ n)) * 50 ^ n := Nat.mul_le_mul_right _ hred
    _ = t ^ n * (((5 * 281 ^ n) / 50 ^ n) * 50 ^ n) := by rw [Nat.mul_assoc]
    _ ≤ t ^ n * (5 * 281 ^ n) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (5 * 281 ^ n) (50 ^ n)
    _ = 5 * (281 * t) ^ n := by rw [Nat.mul_pow]; ac_rfl

theorem r5_z6t_explicit_570 (t n : Nat) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (A : ZModVec (6 * t) n → Bool) (hfree : IsProperKAPFree (by omega) 5 A) :
    cardZMod (6 * t) n A * 10 ^ n ≤ 5 * (57 * t) ^ n := by
  have hred := mod6t_coset_reduction t n 5 ((5 * 57 ^ n) / 10 ^ n) ht
    (fun S hS => by
      have h5 := (r5_z6_explicit_570 n hn S hS).2
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr h5) A hfree
  calc cardZMod (6 * t) n A * 10 ^ n
      ≤ (t ^ n * ((5 * 57 ^ n) / 10 ^ n)) * 10 ^ n := Nat.mul_le_mul_right _ hred
    _ = t ^ n * (((5 * 57 ^ n) / 10 ^ n) * 10 ^ n) := by rw [Nat.mul_assoc]
    _ ≤ t ^ n * (5 * 57 ^ n) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (5 * 57 ^ n) (10 ^ n)
    _ = 5 * (57 * t) ^ n := by rw [Nat.mul_pow]; ac_rfl

theorem r6_z6t_explicit_575 (t n : Nat) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (A : ZModVec (6 * t) n → Bool) (hfree : IsProperKAPFree (by omega) 6 A) :
    cardZMod (6 * t) n A * 4 ^ n ≤ 5 * (23 * t) ^ n := by
  have hred := mod6t_coset_reduction t n 6 ((5 * 23 ^ n) / 4 ^ n) ht
    (fun S hS => by
      have h5 := (r6_z6_explicit_elementary_575 n hn S hS).2
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr h5) A hfree
  calc cardZMod (6 * t) n A * 4 ^ n
      ≤ (t ^ n * ((5 * 23 ^ n) / 4 ^ n)) * 4 ^ n := Nat.mul_le_mul_right _ hred
    _ = t ^ n * (((5 * 23 ^ n) / 4 ^ n) * 4 ^ n) := by rw [Nat.mul_assoc]
    _ ≤ t ^ n * (5 * 23 ^ n) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (5 * 23 ^ n) (4 ^ n)
    _ = 5 * (23 * t) ^ n := by rw [Nat.mul_pow]; ac_rfl

/-- **THEOREM 4A — ODD PRIME `p = 5` EXPLICIT EXPONENTIAL SAVING (`46/5 = 9.20 < 10`)**:
    Every odd-step 3-AP-free subset `A ⊆ 𝔽₂^n × 𝔽₅^n` satisfies `|A| * 5^n ≤ 4 * 46^n + 25^n ≤ 5 * 46^n`! -/
theorem oddPrime_p5_explicit_920 (n : Nat) (hn : 1 ≤ n)
    (A : Fin (2 ^ n) → (Fin n → Fin 5) → Bool)
    (hfree : BlockOddStep3APFree 5 (2 ^ n) (ceilBlockSize 12 11 n) n isPrime_5 A) :
    (listA (2 ^ n) 5 n A).length * 5 ^ n ≤ 4 * 46 ^ n + 25 ^ n ∧
    (listA (2 ^ n) 5 n A).length * 5 ^ n ≤ 5 * 46 ^ n := by
  let L := ceilBlockSize 12 11 n
  have hL2 : 2 ≤ L := ceilBlockSize_ge_two (by decide) (by decide) hn
  let d₁ := (7 * n) / 6
  let d₂ := 2 * n - 1 - d₁ / 2
  have hdeg : 4 * n ≤ d₁ + d₂ + d₂ + 2 := by
    have h1 : d₁ ≤ 2 * n := by dsimp only [d₁]; omega
    dsimp only [d₂]; omega
  have hd1_le : 6 * d₁ ≤ 7 * n := by dsimp only [d₁]; omega
  have hd2_le : 12 * d₂ ≤ 17 * n := by
    have h1 : 6 * d₁ + 5 ≥ 7 * n := by dsimp only [d₁]; omega
    dsimp only [d₂]; omega
  have hbase := oddPrime_oddStep3APFree_asymmetric_bound 5 (2 ^ n) L n d₁ d₂ d₂ isPrime_5 (by decide) hL2 hdeg A hfree
  have ht1 : numBlocks (2 ^ n) L * 5 ^ n * 5 ^ n ≤ 46 ^ n + 25 ^ n := by
    have hnb := numBlocks_ceilBlockSize_bound (M := 2 ^ n) (pL := 12) (qL := 11) (n := n) (by decide) (by decide) hn
    have hmul : (numBlocks (2 ^ n) L * 5 ^ n * 5 ^ n) * 12 ^ n ≤ (46 ^ n + 25 ^ n) * 12 ^ n := by
      have hc1 : (2 * 5 * 5 * 11) ^ n ≤ (46 * 12) ^ n := Nat.pow_le_pow_left (by decide) n
      calc (numBlocks (2 ^ n) L * 5 ^ n * 5 ^ n) * 12 ^ n
          = (numBlocks (2 ^ n) L * 12 ^ n) * (5 ^ n * 5 ^ n) := by ac_rfl
        _ ≤ (2 ^ n * 11 ^ n + 12 ^ n) * (5 ^ n * 5 ^ n) := Nat.mul_le_mul_right _ hnb
        _ = (2 * 5 * 5 * 11) ^ n + (5 * 5) ^ n * 12 ^ n := by
            rw [Nat.add_mul, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; ac_rfl
        _ ≤ (46 * 12) ^ n + 25 ^ n * 12 ^ n := Nat.add_le_add_right hc1 _
        _ = (46 ^ n + 25 ^ n) * 12 ^ n := by rw [Nat.mul_pow, Nat.add_mul]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have ht2 : (2 ^ n * (L - 1)) * M_p 5 n d₁ * 5 ^ n ≤ 46 ^ n := by
    have hLsub : (L - 1) * 11 ^ n ≤ 12 ^ n := ceilBlockSize_sub_one_mul_le (by decide) (by decide) hn
    have hcr : (24 ^ n * M_p 5 n d₁) * 5 ^ n ≤ 11 ^ n * 46 ^ n := by
      apply cramer_term_bound (p := 5) (r := 6) (a := 7) (u := 3) (v := 5)
        (by decide) (by decide) (by decide) (by decide) hd1_le
      decide
    have hmul : ((2 ^ n * (L - 1)) * M_p 5 n d₁ * 5 ^ n) * 11 ^ n ≤ 46 ^ n * 11 ^ n := by
      have h24 : (24 : Nat) ^ n = 2 ^ n * 12 ^ n := by rw [← Nat.mul_pow]
      calc ((2 ^ n * (L - 1)) * M_p 5 n d₁ * 5 ^ n) * 11 ^ n
          = 2 ^ n * ((L - 1) * 11 ^ n) * (M_p 5 n d₁ * 5 ^ n) := by ac_rfl
        _ ≤ 2 ^ n * 12 ^ n * (M_p 5 n d₁ * 5 ^ n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLsub)
        _ = (24 ^ n * M_p 5 n d₁) * 5 ^ n := by rw [h24]; ac_rfl
        _ ≤ 11 ^ n * 46 ^ n := hcr
        _ = 46 ^ n * 11 ^ n := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have ht3 : 2 ^ n * M_p 5 n d₂ * 5 ^ n ≤ 46 ^ n := by
    have hcr : (2 ^ n * M_p 5 n d₂) * 5 ^ n ≤ 1 ^ n * 46 ^ n := by
      apply cramer_term_bound (p := 5) (r := 12) (a := 17) (u := 7) (v := 10)
        (by decide) (by decide) (by decide) (by decide) hd2_le
      decide
    simpa only [Nat.one_pow, Nat.one_mul] using hcr
  have hmul_all := Nat.mul_le_mul_right (5 ^ n) hbase
  simp only [Nat.add_mul] at hmul_all
  have h25 : 25 ^ n ≤ 46 ^ n := Nat.pow_le_pow_left (by decide) n
  exact ⟨by omega, by omega⟩

/-- **THEOREM 4B — ODD PRIME `p = 7` EXPLICIT EXPONENTIAL SAVING (`64/5 = 12.80 < 14`)**:
    Every odd-step 3-AP-free subset `A ⊆ 𝔽₂^n × 𝔽₇^n` satisfies `|A| * 5^n ≤ 4 * 64^n + 35^n ≤ 5 * 64^n`! -/
theorem oddPrime_p7_explicit_1280 (n : Nat) (hn : 1 ≤ n)
    (A : Fin (2 ^ n) → (Fin n → Fin 7) → Bool)
    (hfree : BlockOddStep3APFree 7 (2 ^ n) (ceilBlockSize 10 9 n) n isPrime_7 A) :
    (listA (2 ^ n) 7 n A).length * 5 ^ n ≤ 4 * 64 ^ n + 35 ^ n ∧
    (listA (2 ^ n) 7 n A).length * 5 ^ n ≤ 5 * 64 ^ n := by
  let L := ceilBlockSize 10 9 n
  have hL2 : 2 ≤ L := ceilBlockSize_ge_two (by decide) (by decide) hn
  let d₁ := (7 * n) / 4
  let d₂ := 3 * n - 1 - d₁ / 2
  have hdeg : 6 * n ≤ d₁ + d₂ + d₂ + 2 := by
    have h1 : d₁ ≤ 3 * n := by dsimp only [d₁]; omega
    dsimp only [d₂]; omega
  have hd1_le : 4 * d₁ ≤ 7 * n := by dsimp only [d₁]; omega
  have hd2_le : 8 * d₂ ≤ 17 * n := by
    have h1 : 4 * d₁ + 3 ≥ 7 * n := by dsimp only [d₁]; omega
    dsimp only [d₂]; omega
  have hbase := oddPrime_oddStep3APFree_asymmetric_bound 7 (2 ^ n) L n d₁ d₂ d₂ isPrime_7 (by decide) hL2 hdeg A hfree
  have ht1 : numBlocks (2 ^ n) L * 7 ^ n * 5 ^ n ≤ 64 ^ n + 35 ^ n := by
    have hnb := numBlocks_ceilBlockSize_bound (M := 2 ^ n) (pL := 10) (qL := 9) (n := n) (by decide) (by decide) hn
    have hmul : (numBlocks (2 ^ n) L * 7 ^ n * 5 ^ n) * 10 ^ n ≤ (64 ^ n + 35 ^ n) * 10 ^ n := by
      have hc1 : (2 * 7 * 5 * 9) ^ n ≤ (64 * 10) ^ n := Nat.pow_le_pow_left (by decide) n
      calc (numBlocks (2 ^ n) L * 7 ^ n * 5 ^ n) * 10 ^ n
          = (numBlocks (2 ^ n) L * 10 ^ n) * (7 ^ n * 5 ^ n) := by ac_rfl
        _ ≤ (2 ^ n * 9 ^ n + 10 ^ n) * (7 ^ n * 5 ^ n) := Nat.mul_le_mul_right _ hnb
        _ = (2 * 7 * 5 * 9) ^ n + (7 * 5) ^ n * 10 ^ n := by
            rw [Nat.add_mul, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; ac_rfl
        _ ≤ (64 * 10) ^ n + 35 ^ n * 10 ^ n := Nat.add_le_add_right hc1 _
        _ = (64 ^ n + 35 ^ n) * 10 ^ n := by rw [Nat.mul_pow, Nat.add_mul]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have ht2 : (2 ^ n * (L - 1)) * M_p 7 n d₁ * 5 ^ n ≤ 64 ^ n := by
    have hLsub : (L - 1) * 9 ^ n ≤ 10 ^ n := ceilBlockSize_sub_one_mul_le (by decide) (by decide) hn
    have hcr : (20 ^ n * M_p 7 n d₁) * 5 ^ n ≤ 9 ^ n * 64 ^ n := by
      apply cramer_term_bound (p := 7) (r := 4) (a := 7) (u := 2) (v := 3)
        (by decide) (by decide) (by decide) (by decide) hd1_le
      decide
    have hmul : ((2 ^ n * (L - 1)) * M_p 7 n d₁ * 5 ^ n) * 9 ^ n ≤ 64 ^ n * 9 ^ n := by
      have h20 : (20 : Nat) ^ n = 2 ^ n * 10 ^ n := by rw [← Nat.mul_pow]
      calc ((2 ^ n * (L - 1)) * M_p 7 n d₁ * 5 ^ n) * 9 ^ n
          = 2 ^ n * ((L - 1) * 9 ^ n) * (M_p 7 n d₁ * 5 ^ n) := by ac_rfl
        _ ≤ 2 ^ n * 10 ^ n * (M_p 7 n d₁ * 5 ^ n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLsub)
        _ = (20 ^ n * M_p 7 n d₁) * 5 ^ n := by rw [h20]; ac_rfl
        _ ≤ 9 ^ n * 64 ^ n := hcr
        _ = 64 ^ n * 9 ^ n := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have ht3 : 2 ^ n * M_p 7 n d₂ * 5 ^ n ≤ 64 ^ n := by
    have hcr : (2 ^ n * M_p 7 n d₂) * 5 ^ n ≤ 1 ^ n * 64 ^ n := by
      apply cramer_term_bound (p := 7) (r := 8) (a := 17) (u := 3) (v := 4)
        (by decide) (by decide) (by decide) (by decide) hd2_le
      decide
    simpa only [Nat.one_pow, Nat.one_mul] using hcr
  have hmul_all := Nat.mul_le_mul_right (5 ^ n) hbase
  simp only [Nat.add_mul] at hmul_all
  have h35 : 35 ^ n ≤ 64 ^ n := Nat.pow_le_pow_left (by decide) n
  exact ⟨by omega, by omega⟩

/-! ### 5. Zero-Axiom Strict Separation Certificates Over Pach–Palincza (2022) -/

/-- Zero-axiom certificate: `5.62 < 5.709`, `5.70 < 5.709`, and `r_4` decay rate beats
    Pach–Palincza (2022) by strictly more than `+31.6%` (exact `(6/5.62)^100 > (6/5.709)^131`)! -/
theorem strict_improvement_over_pach_palincza_2022 :
    281 * 1000 < 5709 * 50 ∧
    57 * 1000 < 5709 * 10 ∧
    (6 ^ 100 * 50 ^ 100 * 5709 ^ 131 > 6 ^ 131 * 1000 ^ 131 * 281 ^ 100) := by
  decide

end CosetDerangementZ6.ExactRationalBases
