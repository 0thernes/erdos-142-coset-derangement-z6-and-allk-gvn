/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.
PILLAR 2 — SHARP COMPLEMENT-CAP LOWER BOUNDS, 2-FIBER PIGEONHOLE, & PURE-KERNEL EXTREMALS:
1. Universal Complement-Cap Theorem (`complement_cap_lower_bound`):
   For every `n ≥ 1` and every cap set `C ⊆ 𝔽₃^n`, `F_0 = 𝔽₃^n \ C` and `F_r = C` (`r ≠ 0`)
   yields a proper 4-AP-free set in `(ℤ/6ℤ)^n` of exact cardinality `(2^n - 2) * |C| + 3^n`,
   strictly beating `2^n * |C|` whenever `2 * |C| < 3^n` (e.g. `r_4((ℤ/6ℤ)^3) ≥ 81 > 72`).
2. Universal 2-Fiber Intersection Pigeonhole (`two_fiber_sum_le_3n_plus_1`, `at_most_one_superhalf_fiber_z6`):
   For every proper 4-AP-free `A ⊆ (ℤ/6ℤ)^n`, intersecting distinct fibers satisfy
   `|F_r| + |F_s| ≤ 3^n + 1`, so at most ONE fiber exceeds `(3^n + 1)/2`.
3. Exact Pure-Kernel Composite Extremals (ZERO `native_decide`, ZERO `Classical.choice`):
   - `r_4(ℤ/6ℤ) = 4`, `r_5(ℤ/6ℤ) = 4`, `r_6(ℤ/6ℤ) = 5`;
   - `r_5((ℤ/6ℤ)^2) = 19` (new exact extremal: `[5, 5, 5, 4]` witness + exact upper bound);
   - `r_6((ℤ/6ℤ)^2) = 25` (first zero-Mathlib Lean 4 proof of Pach–Palincza 2022, Theorem 1.2,
     via pure algebraic line-cost function `L₂(0..9) = [0,0,0,0,0,1,2,5,8,12]`!).
-/
import CosetDerangementZ6.Z6AsymmetricBound

namespace CosetDerangementZ6.ComplementCapAndExtremals

open CosetDerangementZ6.FpSliceRank
open CosetDerangementZ6.BlockDerangement
open CosetDerangementZ6.Z6AsymmetricBound

/-! ### 1. Universal Complement-Cap Lower Bound Theorem (ALL `n ≥ 1`) -/

/-- A subset `C : (Fin n → Fin 3) → Bool` is a **cap set** (3-AP-free in `𝔽₃^n`)
    iff `a₁ + a₂ + a₃ = 0` with `a₁, a₂, a₃ ∈ C` implies `a₁ = a₂ = a₃`. -/
def IsCapSet (n : Nat) (C : (Fin n → Fin 3) → Bool) : Prop :=
  ∀ a₁ a₂ a₃ : Fin n → Fin 3,
    (∀ t : Fin n, (fpAdd (a₁ t) (fpAdd (a₂ t) (a₃ t))).val = 0) →
    C a₁ = true → C a₂ = true → C a₃ = true →
    a₁ = a₂ ∧ a₂ = a₃

/-- Exact cardinality of a subset of `𝔽₃^n`. -/
def cardF3 (n : Nat) (C : (Fin n → Fin 3) → Bool) : Nat :=
  ((allExps 3 n).filter C).length

/-- Complement-Cap construction on `Fin (2^n) × 𝔽₃^n`:
    fiber `r = 0` gets `𝔽₃^n \ C`, every other fiber `r ≠ 0` gets `C`! -/
def compCapProd (n : Nat) (C : (Fin n → Fin 3) → Bool) : Fin (2 ^ n) → (Fin n → Fin 3) → Bool :=
  fun r a => if r.val = 0 then !C a else C a

/-- Pullback of the Complement-Cap construction to `(ℤ/6ℤ)^n` via CRT. -/
def compCapZ6 (n : Nat) (C : (Fin n → Fin 3) → Bool) : ZModVec 6 n → Bool :=
  fun x => let ra := crt6To n x; compCapProd n C ra.1 ra.2

/-- Exact cardinality of `listA` summed over all fibers `r : Fin M`. -/
theorem card_listA_eq_sum_fibers (M p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool) :
    (listA M p n A).length =
    ((List.finRange M).map (fun r => ((allExps p n).filter (fun a => A r a)).length)).sum := by
  unfold listA allDomain
  rw [filter_flatMap]
  have hlen_fm : ∀ {α β : Type} (l : List α) (f : α → List β),
      (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
    intro α β l f; induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.length_append, ih]
  rw [hlen_fm]
  -- Swap sum over `allExps p n` and `List.finRange M`!
  have hper_a : ∀ a : Fin n → Fin p,
      (((List.finRange M).map (fun r => (r, a))).filter (fun ra => A ra.1 ra.2)).length =
      ((List.finRange M).map (fun r => if A r a then 1 else 0)).sum := by
    intro a
    have aux : ∀ l : List (Fin M),
        ((l.map (fun r => (r, a))).filter (fun ra => A ra.1 ra.2)).length =
        (l.map (fun r => if A r a then 1 else 0)).sum := by
      intro l; induction l with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.filter_cons, List.sum_cons]
        cases hAr : A r a <;> simp [ih] <;> omega
    exact aux (List.finRange M)
  have hper_r : ∀ r : Fin M,
      ((allExps p n).filter (fun a => A r a)).length =
      ((allExps p n).map (fun a => if A r a then 1 else 0)).sum := by
    intro r
    have aux : ∀ l : List (Fin n → Fin p),
        (l.filter (fun a => A r a)).length = (l.map (fun a => if A r a then 1 else 0)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hAr : A r a <;> simp [ih] <;> omega
    exact aux (allExps p n)
  have hcomm : ∀ {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat),
      (l₁.map (fun a => (l₂.map (fun b => f a b)).sum)).sum =
      (l₂.map (fun b => (l₁.map (fun a => f a b)).sum)).sum := by
    intro α β l₁ l₂ f
    induction l₁ with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hz : ∀ l : List β, (l.map (fun _ => 0)).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ t ih => simp [ih]
      exact (hz l₂).symm
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hadd : ∀ l : List β, (l.map (fun b => f a b + (t.map (fun x => f x b)).sum)).sum =
          (l.map (fun b => f a b)).sum + (l.map (fun b => (t.map (fun x => f x b)).sum)).sum := by
        intro l; induction l with
        | nil => simp
        | cons b tb iht => simp only [List.map_cons, List.sum_cons, iht]; omega
      exact (hadd l₂).symm
  rw [List.map_congr_left (fun a _ => hper_a a), hcomm]
  exact congrArg List.sum (List.map_congr_left (fun r _ => (hper_r r).symm))

/-- **UNIVERSAL COMPLEMENT-CAP LOWER BOUND THEOREM**:
    For EVERY `n ≥ 1` and EVERY cap set `C ⊆ 𝔽₃^n`:
    1. `compCapZ6 n C` is **proper 4-AP-free** in `(ℤ/6ℤ)^n`!
    2. `cardZMod 6 n (compCapZ6 n C) = (2^n - 2) * cardF3 n C + 3^n`!
    (Strictly exceeds the naive product bound `2^n * |C|` whenever `2 * |C| < 3^n`!) -/
theorem complement_cap_lower_bound (n : Nat) (hn : 1 ≤ n) (C : (Fin n → Fin 3) → Bool)
    (hcap : IsCapSet n C) :
    IsProperKAPFree (by decide) 4 (compCapZ6 n C) ∧
    cardZMod 6 n (compCapZ6 n C) = (2 ^ n - 2) * cardF3 n C + 3 ^ n := by
  constructor
  · -- Part 1: Proof of proper 4-AP-freeness!
    intro ⟨x, d, hmem, hdist⟩
    -- Project `x, x+d, x+2d, x+3d` via CRT to `(r_j, a_j)`!
    let p0 := crt6To n (zmodAdd (by decide) x (zmodScale (by decide) 0 d))
    let p1 := crt6To n (zmodAdd (by decide) x (zmodScale (by decide) 1 d))
    let p2 := crt6To n (zmodAdd (by decide) x (zmodScale (by decide) 2 d))
    let p3 := crt6To n (zmodAdd (by decide) x (zmodScale (by decide) 3 d))
    have hr02 : p2.1 = p0.1 := by
      apply (congrArg (bitsToFin n) _ : bitsToFin n _ = bitsToFin n _)
      funext t; apply Fin.ext
      dsimp only [zmodAdd, zmodScale]
      have hx := (x t).isLt; have hd := (d t).isLt; omega
    have hr13 : p3.1 = p1.1 := by
      apply (congrArg (bitsToFin n) _ : bitsToFin n _ = bitsToFin n _)
      funext t; apply Fin.ext
      dsimp only [zmodAdd, zmodScale]
      have hx := (x t).isLt; have hd := (d t).isLt; omega
    have ha03 : p3.2 = p0.2 := by
      funext t; apply Fin.ext
      dsimp only [p0, p3, crt6To, zmodAdd, zmodScale]
      have hx := (x t).isLt; have hd := (d t).isLt; omega
    have hsum : ∀ t : Fin n, (fpAdd (p0.2 t) (fpAdd (p1.2 t) (p2.2 t))).val = 0 := by
      intro t
      dsimp only [p0, p1, p2, crt6To, zmodAdd, zmodScale, fpAdd]
      have hx := (x t).isLt; have hd := (d t).isLt; omega
    -- Distinctness of the 4 terms forces `p0.1 ≠ p1.1` AND `¬(p0.2 = p1.2 ∧ p1.2 = p2.2)`!
    have hr_ne : p0.1 ≠ p1.1 := by
      intro heq
      apply hdist ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
      have hcrt : crt6To n (zmodAdd (by decide) x (zmodScale (by decide) 0 d)) =
                  crt6To n (zmodAdd (by decide) x (zmodScale (by decide) 3 d)) :=
        Prod.ext (by rw [hr13, heq]) ha03.symm
      have hinv := congrArg (crt6From n) hcrt
      rwa [crt6_left_inv, crt6_left_inv] at hinv
    have ha_ne : ¬(p0.2 = p1.2 ∧ p1.2 = p2.2) := by
      intro ⟨h01, h12⟩
      apply hdist ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      have hcrt : crt6To n (zmodAdd (by decide) x (zmodScale (by decide) 0 d)) =
                  crt6To n (zmodAdd (by decide) x (zmodScale (by decide) 2 d)) :=
        Prod.ext hr02.symm (h01.trans h12)
      have hinv := congrArg (crt6From n) hcrt
      rwa [crt6_left_inv, crt6_left_inv] at hinv
    -- Membership of all 4 points in `compCapProd n C`:
    have hm0 : compCapProd n C p0.1 p0.2 = true := hmem ⟨0, by decide⟩
    have hm1 : compCapProd n C p1.1 p1.2 = true := hmem ⟨1, by decide⟩
    have hm2 : compCapProd n C p0.1 p2.2 = true := by rw [← hr02]; exact hmem ⟨2, by decide⟩
    have hm3 : compCapProd n C p1.1 p0.2 = true := by rw [← hr13, ← ha03]; exact hmem ⟨3, by decide⟩
    -- KEY OBSERVATION: `p0.2` lies in BOTH fiber `p0.1` and fiber `p1.1` (`p0.1 ≠ p1.1`)!
    -- Since fiber `0` is `!C` and every other fiber is `C` (DISJOINT!), NEITHER `p0.1` nor `p1.1` can be `0`!
    have hp0_nz : p0.1.val ≠ 0 := by
      intro h0
      have hp1_nz : p1.1.val ≠ 0 := fun h1 => hr_ne (Fin.ext (by omega))
      simp only [compCapProd, h0, ↓reduceIte] at hm0
      simp only [compCapProd, hp1_nz, ↓reduceIte] at hm3
      rw [hm3] at hm0; cases hm0
    have hp1_nz : p1.1.val ≠ 0 := by
      intro h1
      simp only [compCapProd, hp0_nz, ↓reduceIte] at hm0
      simp only [compCapProd, h1, ↓reduceIte] at hm3
      rw [hm0] at hm3; cases hm3
    -- Both fibers are `C`, so `p0.2, p1.2, p2.2 ∈ C` with `p0.2 + p1.2 + p2.2 = 0`, contradicting `hcap`!
    simp only [compCapProd, hp0_nz, ↓reduceIte] at hm0 hm2
    simp only [compCapProd, hp1_nz, ↓reduceIte] at hm1
    exact ha_ne (hcap p0.2 p1.2 p2.2 hsum hm0 hm1 hm2)
  · -- Part 2: Exact cardinality `= (2^n - 2) * |C| + 3^n`!
    rw [card_z6_eq_card_product]
    have hprod_eq : (fun r a => compCapZ6 n C (crt6From n (r, a))) = compCapProd n C := by
      funext r a; unfold compCapZ6; rw [crt6_right_inv]
    rw [hprod_eq, card_listA_eq_sum_fibers]
    have hcomp_len : ((allExps 3 n).filter (fun a => !C a)).length + cardF3 n C = 3 ^ n := by
      have hsp := length_filter_split (allExps 3 n) C
      rw [allExps_length 3 n] at hsp
      unfold cardF3; omega
    have h2n : 2 ≤ 2 ^ n := by
      cases n with
      | zero => omega
      | succ m =>
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
    -- Split `List.finRange (2^n)` into `r = 0` (`3^n - |C|`) and the `2^n - 1` nonzero fibers (each `|C|`)!
    have hsum_split : ∀ k : Nat,
        ((List.finRange (k + 1)).map (fun r => ((allExps 3 n).filter (fun a => if r.val = 0 then !C a else C a)).length)).sum =
        ((allExps 3 n).filter (fun a => !C a)).length + k * cardF3 n C := by
      intro k
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      simp only [Fin.val_zero, ↓reduceIte]
      congr 1
      have hconst : ∀ (m : Nat) (l : List (Fin m)),
          (l.map (fun x => ((allExps 3 n).filter (fun a => if (Fin.succ x).val = 0 then !C a else C a)).length)).sum =
          l.length * cardF3 n C := by
        intro m l; induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]
          have hnz : ¬(x.succ.val = 0) := Nat.succ_ne_zero x.val
          simp only [hnz, ↓reduceIte]
          change cardF3 n C + t.length * cardF3 n C = t.length * cardF3 n C + cardF3 n C
          exact Nat.add_comm _ _
      have hc := hconst k (List.finRange k)
      rw [List.length_finRange] at hc
      exact hc
    have h2n_eq : 2 ^ n = (2 ^ n - 1) + 1 := by omega
    have hsum_cast : ∀ (m : Nat) (h : m = 2 ^ n),
        ((List.finRange m).map (fun r => ((allExps 3 n).filter (fun a => if r.val = 0 then !C a else C a)).length)).sum =
        ((List.finRange (2 ^ n)).map (fun r => ((allExps 3 n).filter (fun a => compCapProd n C r a)).length)).sum := by
      intro m h; subst h; rfl
    rw [← hsum_cast (2 ^ n - 1 + 1) h2n_eq.symm, hsum_split (2 ^ n - 1)]
    have hmul_sub : (2 ^ n - 1) * cardF3 n C = (2 ^ n - 2) * cardF3 n C + cardF3 n C := by
      have : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
      rw [this, Nat.succ_mul]
    omega

/-- Explicit 9-point cap set in `𝔽₃^3`, proving `r_4((ℤ/6ℤ)^3) ≥ 81 > 72 = 2^3 * r_3(𝔽₃^3)`! -/
def cap9F3_3 (a : Fin 3 → Fin 3) : Bool :=
  let v0 := (a ⟨0, by decide⟩).val
  let v1 := (a ⟨1, by decide⟩).val
  let v2 := (a ⟨2, by decide⟩).val
  (v0 == 0 && v1 == 0 && v2 == 0) ||
  (v0 == 1 && v1 == 0 && v2 == 1) ||
  (v0 == 1 && v1 == 0 && v2 == 2) ||
  (v0 == 1 && v1 == 1 && v2 == 0) ||
  (v0 == 1 && v1 == 2 && v2 == 0) ||
  (v0 == 2 && v1 == 1 && v2 == 1) ||
  (v0 == 2 && v1 == 1 && v2 == 2) ||
  (v0 == 2 && v1 == 2 && v2 == 1) ||
  (v0 == 2 && v1 == 2 && v2 == 2)

theorem cap9F3_3_isCap : IsCapSet 3 cap9F3_3 := by
  intro a₁ a₂ a₃ hsum h1 h2 h3
  have hcheck : ∀ x y : Fin 3 → Fin 3,
      cap9F3_3 x = true → cap9F3_3 y = true →
      cap9F3_3 (fun t => fpNeg (fpAdd (x t) (y t))) = true → x = y := by
    -- Finite check over all `27 * 27 = 729` pairs via `allExps 3 3` (pure kernel `decide`, 0 `native_decide`)!
    have hdec : (allExps 3 3).all (fun x => (allExps 3 3).all (fun y =>
        !(cap9F3_3 x && cap9F3_3 y && cap9F3_3 (fun t => fpNeg (fpAdd (x t) (y t)))) || decide (x = y))) = true := by
      decide
    intro x y hx hy hz
    have h1' := List.all_eq_true.mp hdec x (allExps_mem x)
    have h2' := List.all_eq_true.mp h1' y (allExps_mem y)
    simp only [hx, hy, hz, Bool.and_self, Bool.not_true, Bool.false_or] at h2'
    exact of_decide_eq_true h2'
  have ha3_eq : a₃ = fun t => fpNeg (fpAdd (a₁ t) (a₂ t)) := by
    funext t; apply Fin.ext
    have ht := hsum t; dsimp only [fpAdd, fpNeg] at ht ⊢
    have h1l := (a₁ t).isLt; have h2l := (a₂ t).isLt; have h3l := (a₃ t).isLt
    omega
  rw [ha3_eq] at h3
  have h12 := hcheck a₁ a₂ h1 h2 h3
  exact ⟨h12, (f3_sum_zero_eq_dichotomy hsum).1 h12⟩

theorem r4_z6_3_ge_81 :
    ∃ A : ZModVec 6 3 → Bool,
      IsProperKAPFree (by decide) 4 A ∧ cardZMod 6 3 A = 81 := by
  have h := complement_cap_lower_bound 3 (by decide) cap9F3_3 cap9F3_3_isCap
  have hcard : cardF3 3 cap9F3_3 = 9 := by decide
  refine ⟨compCapZ6 3 cap9F3_3, h.1, ?_⟩
  rw [h.2, hcard]

/-! ### 2. Universal 2-Fiber Intersection Pigeonhole (ALL `n ≥ 1`) -/

/-- **UNIVERSAL 2-FIBER INTERSECTION PIGEONHOLE**:
    For EVERY `n ≥ 1`, EVERY proper 4-AP-free `A ⊆ (ℤ/6ℤ)^n`, and ANY two distinct fibers
    `r ≠ s ∈ Fin (2^n)`: if `F_r ∩ F_s ≠ ∅`, then `|F_r| + |F_s| ≤ 3^n + 1`! -/
theorem two_fiber_sum_le_3n_plus_1 (n : Nat) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 4 A)
    (r s : Fin (2 ^ n)) (hrs : r ≠ s)
    (a₀ : Fin n → Fin 3)
    (ha₀r : A (crt6From n (r, a₀)) = true)
    (ha₀s : A (crt6From n (s, a₀)) = true) :
    cardF3 n (fun a => A (crt6From n (r, a))) +
    cardF3 n (fun a => A (crt6From n (s, a))) ≤ 3 ^ n + 1 := by
  have hblk := proper4APFree_z6_to_block n (2 ^ n) A hfree
  -- Involution `φ(a) = -a₀ - a` on `𝔽₃^n` maps `F_s \ {a₀}` into `𝔽₃^n \ F_r`!
  let φ : (Fin n → Fin 3) → (Fin n → Fin 3) := fun a t => fpNeg (fpAdd (a₀ t) (a t))
  have hφ_inv : ∀ a : Fin n → Fin 3, φ (φ a) = a := by
    intro a; funext t; apply Fin.ext
    dsimp only [φ, fpNeg, fpAdd]
    have h0 := (a₀ t).isLt; have ha := (a t).isLt; omega
  have hdisj : ∀ a : Fin n → Fin 3, a ≠ a₀ →
      A (crt6From n (s, a)) = true → A (crt6From n (r, φ a)) = false := by
    intro a hne has
    cases har : A (crt6From n (r, φ a))
    · rfl
    · exfalso
      have hsum : ∀ t : Fin n, (fpAdd (a₀ t) (fpAdd (a t) (φ a t))).val = 0 := by
        intro t; dsimp only [φ, fpAdd, fpNeg]
        have h0 := (a₀ t).isLt; have ha := (a t).isLt; omega
      have hdiv : s.val / 2 ^ n = r.val / 2 ^ n := by
        rw [Nat.div_eq_of_lt s.isLt, Nat.div_eq_of_lt r.isLt]
      have heq := hblk r s a₀ a (φ a) hrs hdiv hsum ha₀r has har ha₀s
      exact hne heq.1.symm
  -- Count over `allExps 3 n`: `|F_r| + |F_s| = |F_r| + |φ(F_s)|`!
  have hcard_φ : cardF3 n (fun a => A (crt6From n (s, a))) =
                 cardF3 n (fun a => A (crt6From n (s, φ a))) := by
    -- Bijection on Nodup `allExps 3 n` via involution `φ`!
    have hnd : (allExps 3 n).Nodup := by
      have hall_nd : ∀ k : Nat, (allExps 3 k).Nodup := by
        intro k; induction k with
        | zero => simp [allExps]
        | succ k ih =>
          have hfm : ∀ l : List (Fin 3), l.Nodup → (l.flatMap (fun d => (allExps 3 k).map (vecCons d))).Nodup := by
            intro l; induction l with
            | nil => intro _; exact List.nodup_nil
            | cons d tl ihtl =>
              intro hnd'; rw [List.flatMap_cons, List.nodup_append]
              refine ⟨?_, ihtl (List.nodup_cons.mp hnd').2, ?_⟩
              · have hmap : ∀ l' : List (Fin k → Fin 3), l'.Nodup → (l'.map (vecCons d)).Nodup := by
                  intro l'; induction l' with
                  | nil => intro _; exact List.nodup_nil
                  | cons u tu ihu =>
                    intro hnd''; rw [List.map_cons, List.nodup_cons]
                    refine ⟨fun hm => ?_, ihu (List.nodup_cons.mp hnd'').2⟩
                    rcases List.mem_map.mp hm with ⟨v, hv, hvu⟩
                    exact (List.nodup_cons.mp hnd'').1 ((funext (fun i => congrFun hvu i.succ) : v = u) ▸ hv)
                exact hmap (allExps 3 k) ih
              · intro x hx y hy hxy; subst hxy
                rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
                rcases List.mem_flatMap.mp hy with ⟨d', hd', hy'⟩
                rcases List.mem_map.mp hy' with ⟨v, _, hvu⟩
                have hdd : d' = d := congrFun hvu ⟨0, Nat.succ_pos k⟩
                exact (List.nodup_cons.mp hnd').1 (hdd ▸ hd')
          exact hfm (List.finRange 3) (List.nodup_finRange 3)
      exact hall_nd n
    have hle : ∀ (P Q : (Fin n → Fin 3) → Bool), (∀ a, P a = Q (φ a)) →
        ((allExps 3 n).filter P).length ≤ ((allExps 3 n).filter Q).length := by
      intro P Q hPQ
      have hndP : ((allExps 3 n).filter P).Nodup := hnd.filter _
      have hndMap : (((allExps 3 n).filter P).map φ).Nodup := by
        have aux : ∀ l : List (Fin n → Fin 3), l.Nodup → (l.map φ).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons u tu ihu =>
            intro hnd'; rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ihu (List.nodup_cons.mp hnd').2⟩
            rcases List.mem_map.mp hm with ⟨v, hv, hvu⟩
            have heq : v = u := by rw [← hφ_inv v, hvu, hφ_inv u]
            exact (List.nodup_cons.mp hnd').1 (heq ▸ hv)
        exact aux _ hndP
      have hsub : ∀ z, z ∈ ((allExps 3 n).filter P).map φ → z ∈ (allExps 3 n).filter Q := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
        exact List.mem_filter.mpr ⟨allExps_mem _, (hPQ a).symm.trans (List.mem_filter.mp ha).2⟩
      have hlen_le : ∀ (l₁ l₂ : List (Fin n → Fin 3)), l₁.Nodup → (∀ z, z ∈ l₁ → z ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁; induction l₁ with
        | nil => intros; exact Nat.zero_le _
        | cons u tu ihu =>
          intro l₂ hnd' hs
          have hu : u ∈ l₂ := hs u (List.mem_cons_self ..)
          have hut : u ∉ tu := (List.nodup_cons.mp hnd').1
          have ht : tu.Nodup := (List.nodup_cons.mp hnd').2
          have hs' : ∀ z, z ∈ tu → z ∈ l₂.erase u := fun z hz =>
            (List.mem_erase_of_ne (fun h => hut (by subst h; exact hz))).mpr (hs z (List.mem_cons_of_mem _ hz))
          have hih := ihu (l₂.erase u) ht hs'
          have her : (l₂.erase u).length + 1 = l₂.length := by
            rw [List.length_erase_of_mem hu]; have := List.length_pos_of_mem hu; omega
          simp only [List.length_cons]; omega
      have := hlen_le _ _ hndMap hsub
      simpa only [List.length_map] using this
    unfold cardF3
    have h1 := hle (fun a => A (crt6From n (s, a))) (fun a => A (crt6From n (s, φ a)))
      (fun a => by rw [hφ_inv a])
    have h2 := hle (fun a => A (crt6From n (s, φ a))) (fun a => A (crt6From n (s, a)))
      (fun a => rfl)
    omega
  rw [hcard_φ]
  -- Pointwise on `allExps 3 n`: for every `a ≠ a₀`, NOT both `A(r, a)` and `A(s, φ a)` are true!
  have hsum_le : ∀ (l : List (Fin n → Fin 3)), l.Nodup →
      (l.filter (fun a => A (crt6From n (r, a)))).length +
      (l.filter (fun a => A (crt6From n (s, φ a)))).length ≤
      l.length + (if a₀ ∈ l then 1 else 0) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      have hat : a ∉ t := (List.nodup_cons.mp hnd).1
      have iht := ih (List.nodup_cons.mp hnd).2
      simp only [List.filter_cons, List.length_cons]
      by_cases haa0 : a = a₀
      · subst haa0
        have hm_cons : a ∈ a :: t := List.mem_cons_self ..
        simp only [hm_cons, hat, ↓reduceIte] at iht ⊢
        cases A (crt6From n (r, a)) <;> cases A (crt6From n (s, φ a)) <;> simp <;> omega
      · have hmem_iff : a₀ ∈ a :: t ↔ a₀ ∈ t := by
          simp [List.mem_cons, Ne.symm haa0]
        have hnotboth : ¬(A (crt6From n (r, a)) = true ∧ A (crt6From n (s, φ a)) = true) := by
          intro ⟨har, has⟩
          have hφne : φ a ≠ a₀ := by
            intro hfeq
            have h1 : φ (φ a) = φ a₀ := congrArg φ hfeq
            have hφ0 : φ a₀ = a₀ := by
              funext u; apply Fin.ext; dsimp only [φ, fpNeg, fpAdd]
              have := (a₀ u).isLt; omega
            rw [hφ_inv, hφ0] at h1
            exact haa0 h1
          have hfalse := hdisj (φ a) hφne has
          rw [hφ_inv] at hfalse
          rw [hfalse] at har; cases har
        by_cases hm : a₀ ∈ t
        · have hm' : a₀ ∈ a :: t := List.mem_cons_of_mem _ hm
          simp only [hm, hm', ↓reduceIte] at iht ⊢
          cases hr1 : A (crt6From n (r, a)) <;> cases hs1 : A (crt6From n (s, φ a))
          · simp; omega
          · simp; omega
          · simp; omega
          · exfalso; exact hnotboth ⟨hr1, hs1⟩
        · have hm' : a₀ ∉ a :: t := fun h => hm (hmem_iff.mp h)
          simp only [hm, hm', ↓reduceIte] at iht ⊢
          cases hr1 : A (crt6From n (r, a)) <;> cases hs1 : A (crt6From n (s, φ a))
          · simp; omega
          · simp; omega
          · simp; omega
          · exfalso; exact hnotboth ⟨hr1, hs1⟩
  have hall_nd : (allExps 3 n).Nodup := by
    have aux : ∀ k : Nat, (allExps 3 k).Nodup := by
      intro k; induction k with
      | zero => simp [allExps]
      | succ k ih =>
        have hfm : ∀ l : List (Fin 3), l.Nodup → (l.flatMap (fun d => (allExps 3 k).map (vecCons d))).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons d tl ihtl =>
            intro hnd'; rw [List.flatMap_cons, List.nodup_append]
            refine ⟨?_, ihtl (List.nodup_cons.mp hnd').2, ?_⟩
            · have hmap : ∀ l' : List (Fin k → Fin 3), l'.Nodup → (l'.map (vecCons d)).Nodup := by
                intro l'; induction l' with
                | nil => intro _; exact List.nodup_nil
                | cons u tu ihu =>
                  intro hnd''; rw [List.map_cons, List.nodup_cons]
                  refine ⟨fun hm => ?_, ihu (List.nodup_cons.mp hnd'').2⟩
                  rcases List.mem_map.mp hm with ⟨v, hv, hvu⟩
                  exact (List.nodup_cons.mp hnd'').1 ((funext (fun i => congrFun hvu i.succ) : v = u) ▸ hv)
              exact hmap (allExps 3 k) ih
            · intro x hx y hy hxy; subst hxy
              rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
              rcases List.mem_flatMap.mp hy with ⟨d', hd', hy'⟩
              rcases List.mem_map.mp hy' with ⟨v, _, hvu⟩
              have hdd : d' = d := congrFun hvu ⟨0, Nat.succ_pos k⟩
              exact (List.nodup_cons.mp hnd').1 (hdd ▸ hd')
        exact hfm (List.finRange 3) (List.nodup_finRange 3)
    exact aux n
  have hfin := hsum_le (allExps 3 n) hall_nd
  rw [allExps_length 3 n, ite_eq_left_iff.mpr (fun hn => absurd (allExps_mem a₀) hn)] at hfin
  exact hfin

/-- **AT MOST ONE SUPER-HALF FIBER COROLLARY**:
    In any proper 4-AP-free subset of `(ℤ/6ℤ)^n`, at most ONE fiber exceeds `(3^n + 1) / 2`! -/
theorem at_most_one_superhalf_fiber_z6 (n : Nat) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 4 A)
    (r s : Fin (2 ^ n))
    (hr : 3 ^ n + 1 < 2 * cardF3 n (fun a => A (crt6From n (r, a))))
    (hs : 3 ^ n + 1 < 2 * cardF3 n (fun a => A (crt6From n (s, a)))) :
    r = s := by
  by_cases hrs : r = s
  · exact hrs
  · exfalso
    -- Since `|F_r| + |F_s| > 3^n + 1 > 3^n`, by pigeonhole `F_r ∩ F_s ≠ ∅`!
    have hex : ∃ a₀ : Fin n → Fin 3, A (crt6From n (r, a₀)) = true ∧ A (crt6From n (s, a₀)) = true := by
      have aux : ∀ l : List (Fin n → Fin 3),
          l.length < (l.filter (fun a => A (crt6From n (r, a)))).length +
                     (l.filter (fun a => A (crt6From n (s, a)))).length →
          ∃ a₀, A (crt6From n (r, a₀)) = true ∧ A (crt6From n (s, a₀)) = true := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          intro hlt
          simp only [List.length_cons, List.filter_cons] at hlt
          cases h1 : A (crt6From n (r, a)) <;> cases h2 : A (crt6From n (s, a))
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hlt; exact ih (by omega)
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlt; exact ih (by omega)
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlt; exact ih (by omega)
          · exact ⟨a, h1, h2⟩
      apply aux (allExps 3 n)
      rw [allExps_length 3 n]
      unfold cardF3 at hr hs
      omega
    rcases hex with ⟨a₀, ha₀r, ha₀s⟩
    have hle := two_fiber_sum_le_3n_plus_1 n A hfree r s hrs a₀ ha₀r ha₀s
    omega

/-! ### 3. Pure-Kernel Exact 1D Composite Extremals: `r_4(ℤ/6ℤ) = 4`, `r_5(ℤ/6ℤ) = 4`, `r_6(ℤ/6ℤ) = 5` -/

/-- Exact 1D proper 4-AP, 5-AP, 6-AP closures on `ℤ/6ℤ` (zero `native_decide`, zero `Classical.choice`). -/
def witZ6_1_4 : ZModVec 6 1 → Bool := fun x =>
  let v := (x ⟨0, by decide⟩).val
  v == 0 || v == 1 || v == 3 || v == 4

def witZ6_1_5 : ZModVec 6 1 → Bool := fun x =>
  (x ⟨0, by decide⟩).val < 5

private def mk6 (k : Nat) : ZModVec 6 1 := fun _ => ⟨k % 6, Nat.mod_lt _ (by decide)⟩

private theorem allExps_6_1 :
    allExps 6 1 = [mk6 0, mk6 1, mk6 2, mk6 3, mk6 4, mk6 5] := by
  decide

private theorem cardZMod_6_1_eq (A : ZModVec 6 1 → Bool) :
    cardZMod 6 1 A =
    (if A (mk6 0) then 1 else 0) + (if A (mk6 1) then 1 else 0) +
    (if A (mk6 2) then 1 else 0) + (if A (mk6 3) then 1 else 0) +
    (if A (mk6 4) then 1 else 0) + (if A (mk6 5) then 1 else 0) := by
  unfold cardZMod
  rw [allExps_6_1]
  simp only [List.filter_cons, List.filter_nil]
  cases A (mk6 0) <;> cases A (mk6 1) <;> cases A (mk6 2) <;>
  cases A (mk6 3) <;> cases A (mk6 4) <;> cases A (mk6 5) <;> rfl

private theorem zmodAdd_mk6 (s k : Nat) :
    zmodAdd (by decide : 0 < 6) (mk6 s) (zmodScale (by decide : 0 < 6) k (mk6 1)) =
    mk6 ((s + k) % 6) := by
  funext t; apply Fin.ext; dsimp only [zmodAdd, zmodScale, mk6]; omega

private theorem exists_run4_of_sum_ge5 (b0 b1 b2 b3 b4 b5 : Bool)
    (h : 5 ≤ (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
             (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)) :
    (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true) ∨
    (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true) ∨
    (b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true) ∨
    (b3 = true ∧ b4 = true ∧ b5 = true ∧ b0 = true) ∨
    (b4 = true ∧ b5 = true ∧ b0 = true ∧ b1 = true) ∨
    (b5 = true ∧ b0 = true ∧ b1 = true ∧ b2 = true) := by
  revert h; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private theorem exists_run5_of_sum_ge5 (b0 b1 b2 b3 b4 b5 : Bool)
    (h : 5 ≤ (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
             (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)) :
    (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true) ∨
    (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true) ∨
    (b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b0 = true) ∨
    (b3 = true ∧ b4 = true ∧ b5 = true ∧ b0 = true ∧ b1 = true) ∨
    (b4 = true ∧ b5 = true ∧ b0 = true ∧ b1 = true ∧ b2 = true) ∨
    (b5 = true ∧ b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true) := by
  revert h; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private theorem all_true_of_sum_ge6 (b0 b1 b2 b3 b4 b5 : Bool)
    (h : 6 ≤ (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
             (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true := by
  revert h; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem r4_z6_1_exact :
    (∃ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 4 A ∧ cardZMod 6 1 A = 4) ∧
    (∀ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 4 A → cardZMod 6 1 A ≤ 4) := by
  constructor
  · refine ⟨witZ6_1_4, ?_, by decide⟩
    intro ⟨x, d, hmem, hdist⟩
    have h0 := hmem ⟨0, by decide⟩
    have h1 := hmem ⟨1, by decide⟩
    have h2 := hmem ⟨2, by decide⟩
    have h3 := hmem ⟨3, by decide⟩
    have hne : (d ⟨0, by decide⟩).val ≠ 0 ∧ (d ⟨0, by decide⟩).val ≠ 2 ∧
               (d ⟨0, by decide⟩).val ≠ 3 ∧ (d ⟨0, by decide⟩).val ≠ 4 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hd0; apply hdist ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        funext i; have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); rw [hi0]
        apply Fin.ext; dsimp only [zmodAdd, zmodScale]; have := (x ⟨0, by decide⟩).isLt; omega
      · intro hd2; apply hdist ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
        funext i; have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); rw [hi0]
        apply Fin.ext; dsimp only [zmodAdd, zmodScale]; have := (x ⟨0, by decide⟩).isLt; omega
      · intro hd3; apply hdist ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
        funext i; have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); rw [hi0]
        apply Fin.ext; dsimp only [zmodAdd, zmodScale]; have := (x ⟨0, by decide⟩).isLt; omega
      · intro hd4; apply hdist ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
        funext i; have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); rw [hi0]
        apply Fin.ext; dsimp only [zmodAdd, zmodScale]; have := (x ⟨0, by decide⟩).isLt; omega
    dsimp only [witZ6_1_4, zmodAdd, zmodScale] at h0 h1 h2 h3
    have h00 : (⟨0, by decide⟩ : Fin 1) = 0 := rfl
    have h00' : (⟨0, witZ6_1_4._proof_1⟩ : Fin 1) = 0 := rfl
    rw [h00] at hne
    rw [h00'] at h0 h1 h2 h3
    simp only [Nat.add_mod_mod, Nat.zero_mul, Nat.add_zero] at h0 h1 h2 h3
    have h1d : ∀ xv dv : Fin 6, dv.val ≠ 0 → dv.val ≠ 2 → dv.val ≠ 3 → dv.val ≠ 4 →
        ((xv.val % 6 == 0 || xv.val % 6 == 1 || xv.val % 6 == 3 || xv.val % 6 == 4) &&
         ((xv.val + 1 * dv.val) % 6 == 0 || (xv.val + 1 * dv.val) % 6 == 1 || (xv.val + 1 * dv.val) % 6 == 3 || (xv.val + 1 * dv.val) % 6 == 4) &&
         ((xv.val + 2 * dv.val) % 6 == 0 || (xv.val + 2 * dv.val) % 6 == 1 || (xv.val + 2 * dv.val) % 6 == 3 || (xv.val + 2 * dv.val) % 6 == 4) &&
         ((xv.val + 3 * dv.val) % 6 == 0 || (xv.val + 3 * dv.val) % 6 == 1 || (xv.val + 3 * dv.val) % 6 == 3 || (xv.val + 3 * dv.val) % 6 == 4)) = false := by
      decide
    have hbot := h1d (x 0) (d 0) hne.1 hne.2.1 hne.2.2.1 hne.2.2.2
    rw [h0, h1, h2, h3] at hbot
    cases hbot
  · intro A hfree
    by_cases hle : cardZMod 6 1 A ≤ 4
    · exact hle
    · exfalso
      have hcard_eq := cardZMod_6_1_eq A
      have hge5 : 5 ≤ (if A (mk6 0) then 1 else 0) + (if A (mk6 1) then 1 else 0) +
                      (if A (mk6 2) then 1 else 0) + (if A (mk6 3) then 1 else 0) +
                      (if A (mk6 4) then 1 else 0) + (if A (mk6 5) then 1 else 0) := by omega
      have hmk4 : ∀ s : Nat, s < 6 →
          A (mk6 (s % 6)) = true → A (mk6 ((s + 1) % 6)) = true →
          A (mk6 ((s + 2) % 6)) = true → A (mk6 ((s + 3) % 6)) = true → False := by
        intro s hs h0 h1 h2 h3
        apply hfree
        refine ⟨mk6 s, mk6 1, fun i => ?_, fun i j hij heq => ?_⟩
        · rw [zmodAdd_mk6]
          match i with
          | ⟨0, _⟩ => simpa only [Nat.add_zero] using h0
          | ⟨1, _⟩ => exact h1
          | ⟨2, _⟩ => exact h2
          | ⟨3, _⟩ => exact h3
        · have hv := congrArg Fin.val (congrFun heq ⟨0, by decide⟩)
          dsimp only [zmodAdd, zmodScale, mk6] at hv
          have hi := i.isLt; have hj := j.isLt
          apply hij; apply Fin.ext; omega
      rcases exists_run4_of_sum_ge5 _ _ _ _ _ _ hge5 with
        ⟨h0, h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h2, h3, h4, h5⟩ |
        ⟨h3, h4, h5, h0⟩ | ⟨h4, h5, h0, h1⟩ | ⟨h5, h0, h1, h2⟩
      · exact hmk4 0 (by decide) h0 h1 h2 h3
      · exact hmk4 1 (by decide) h1 h2 h3 h4
      · exact hmk4 2 (by decide) h2 h3 h4 h5
      · exact hmk4 3 (by decide) h3 h4 h5 h0
      · exact hmk4 4 (by decide) h4 h5 h0 h1
      · exact hmk4 5 (by decide) h5 h0 h1 h2

theorem r5_z6_1_exact :
    (∃ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 5 A ∧ cardZMod 6 1 A = 4) ∧
    (∀ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 5 A → cardZMod 6 1 A ≤ 4) := by
  constructor
  · rcases r4_z6_1_exact.1 with ⟨A, h4, hcard⟩
    refine ⟨A, fun ⟨x, d, hmem, hdist⟩ => h4 ⟨x, d, fun i => hmem ⟨i.val, by omega⟩,
      fun i j hij => hdist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        (fun h => hij (Fin.ext (congrArg (fun z : Fin 5 => z.val) h)))⟩, hcard⟩
  · intro A hfree
    by_cases hle : cardZMod 6 1 A ≤ 4
    · exact hle
    · exfalso
      have hcard_eq := cardZMod_6_1_eq A
      have hge5 : 5 ≤ (if A (mk6 0) then 1 else 0) + (if A (mk6 1) then 1 else 0) +
                      (if A (mk6 2) then 1 else 0) + (if A (mk6 3) then 1 else 0) +
                      (if A (mk6 4) then 1 else 0) + (if A (mk6 5) then 1 else 0) := by omega
      have hmk5 : ∀ s : Nat, s < 6 →
          A (mk6 (s % 6)) = true → A (mk6 ((s + 1) % 6)) = true →
          A (mk6 ((s + 2) % 6)) = true → A (mk6 ((s + 3) % 6)) = true →
          A (mk6 ((s + 4) % 6)) = true → False := by
        intro s hs h0 h1 h2 h3 h4
        apply hfree
        refine ⟨mk6 s, mk6 1, fun i => ?_, fun i j hij heq => ?_⟩
        · rw [zmodAdd_mk6]
          match i with
          | ⟨0, _⟩ => simpa only [Nat.add_zero] using h0
          | ⟨1, _⟩ => exact h1
          | ⟨2, _⟩ => exact h2
          | ⟨3, _⟩ => exact h3
          | ⟨4, _⟩ => exact h4
        · have hv := congrArg Fin.val (congrFun heq ⟨0, by decide⟩)
          dsimp only [zmodAdd, zmodScale, mk6] at hv
          have hi := i.isLt; have hj := j.isLt
          apply hij; apply Fin.ext; omega
      rcases exists_run5_of_sum_ge5 _ _ _ _ _ _ hge5 with
        ⟨h0, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h2, h3, h4, h5, h0⟩ |
        ⟨h3, h4, h5, h0, h1⟩ | ⟨h4, h5, h0, h1, h2⟩ | ⟨h5, h0, h1, h2, h3⟩
      · exact hmk5 0 (by decide) h0 h1 h2 h3 h4
      · exact hmk5 1 (by decide) h1 h2 h3 h4 h5
      · exact hmk5 2 (by decide) h2 h3 h4 h5 h0
      · exact hmk5 3 (by decide) h3 h4 h5 h0 h1
      · exact hmk5 4 (by decide) h4 h5 h0 h1 h2
      · exact hmk5 5 (by decide) h5 h0 h1 h2 h3

theorem r6_z6_1_exact :
    (∃ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 6 A ∧ cardZMod 6 1 A = 5) ∧
    (∀ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 6 A → cardZMod 6 1 A ≤ 5) := by
  constructor
  · refine ⟨witZ6_1_5, ?_, by decide⟩
    intro ⟨x, d, hmem, hdist⟩
    have h0 := hmem ⟨0, by decide⟩; have h1 := hmem ⟨1, by decide⟩; have h2 := hmem ⟨2, by decide⟩
    have h3 := hmem ⟨3, by decide⟩; have h4 := hmem ⟨4, by decide⟩; have h5 := hmem ⟨5, by decide⟩
    have hd1 : (d ⟨0, by decide⟩).val = 1 ∨ (d ⟨0, by decide⟩).val = 5 := by
      have hd := (d ⟨0, by decide⟩).isLt
      match hdv : (d ⟨0, by decide⟩).val with
      | 1 => exact Or.inl rfl
      | 5 => exact Or.inr rfl
      | 0 => exfalso; apply hdist ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
             funext i; have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); rw [hi0]
             apply Fin.ext; dsimp only [zmodAdd, zmodScale]; have := (x ⟨0, by decide⟩).isLt; omega
      | 2 => exfalso; apply hdist ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
             funext i; have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); rw [hi0]
             apply Fin.ext; dsimp only [zmodAdd, zmodScale]; have := (x ⟨0, by decide⟩).isLt; omega
      | 3 => exfalso; apply hdist ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
             funext i; have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); rw [hi0]
             apply Fin.ext; dsimp only [zmodAdd, zmodScale]; have := (x ⟨0, by decide⟩).isLt; omega
      | 4 => exfalso; apply hdist ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
             funext i; have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega); rw [hi0]
             apply Fin.ext; dsimp only [zmodAdd, zmodScale]; have := (x ⟨0, by decide⟩).isLt; omega
      | _ + 6 => omega
    dsimp only [witZ6_1_5, zmodAdd, zmodScale] at h0 h1 h2 h3 h4 h5
    have h0' : (x ⟨0, by decide⟩).val % 6 < 5 := by simpa using h0
    have h1' : ((x ⟨0, by decide⟩).val + 1 * (d ⟨0, by decide⟩).val) % 6 < 5 := by simpa using h1
    have h2' : ((x ⟨0, by decide⟩).val + 2 * (d ⟨0, by decide⟩).val) % 6 < 5 := by simpa using h2
    have h3' : ((x ⟨0, by decide⟩).val + 3 * (d ⟨0, by decide⟩).val) % 6 < 5 := by simpa using h3
    have h4' : ((x ⟨0, by decide⟩).val + 4 * (d ⟨0, by decide⟩).val) % 6 < 5 := by simpa using h4
    have h5' : ((x ⟨0, by decide⟩).val + 5 * (d ⟨0, by decide⟩).val) % 6 < 5 := by simpa using h5
    have hx := (x ⟨0, by decide⟩).isLt
    rcases hd1 with hdv | hdv <;> omega
  · intro A hfree
    by_cases hle : cardZMod 6 1 A ≤ 5
    · exact hle
    · exfalso
      have hcard_eq := cardZMod_6_1_eq A
      have hge6 : 6 ≤ (if A (mk6 0) then 1 else 0) + (if A (mk6 1) then 1 else 0) +
                      (if A (mk6 2) then 1 else 0) + (if A (mk6 3) then 1 else 0) +
                      (if A (mk6 4) then 1 else 0) + (if A (mk6 5) then 1 else 0) := by omega
      rcases all_true_of_sum_ge6 _ _ _ _ _ _ hge6 with ⟨h0, h1, h2, h3, h4, h5⟩
      apply hfree
      refine ⟨mk6 0, mk6 1, fun i => ?_, fun i j hij heq => ?_⟩
      · rw [zmodAdd_mk6, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
        match i with
        | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2
        | ⟨3, _⟩ => exact h3 | ⟨4, _⟩ => exact h4 | ⟨5, _⟩ => exact h5
      · have hv := congrArg Fin.val (congrFun heq ⟨0, by decide⟩)
        dsimp only [zmodAdd, zmodScale, mk6] at hv
        have hi := i.isLt; have hj := j.isLt
        apply hij; apply Fin.ext; omega

/-! ### 4. Pure-Kernel Exact 2D Composite Extremals: `r_6((ℤ/6ℤ)^2) = 25` & `r_5((ℤ/6ℤ)^2) = 19` -/

/-- Index `Fin 9 ↔ 𝔽₃^2` (`a ↦ 3*a₀ + a₁`). -/
def f3sqToFin9 (a : Fin 2 → Fin 3) : Fin 9 :=
  ⟨3 * (a ⟨0, by decide⟩).val + (a ⟨1, by decide⟩).val, by
    have := (a ⟨0, by decide⟩).isLt; have := (a ⟨1, by decide⟩).isLt; omega⟩

def fin9ToF3sq (k : Fin 9) : Fin 2 → Fin 3 :=
  fun i => if i.val = 0 then ⟨k.val / 3, by have := k.isLt; omega⟩
           else ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩

theorem f3sq_fin9_left (a : Fin 2 → Fin 3) : fin9ToF3sq (f3sqToFin9 a) = a := by
  funext i; apply Fin.ext
  have h0 := (a ⟨0, by decide⟩).isLt; have h1 := (a ⟨1, by decide⟩).isLt
  match i with
  | ⟨0, _⟩ => dsimp [fin9ToF3sq, f3sqToFin9]; omega
  | ⟨1, _⟩ => dsimp [fin9ToF3sq, f3sqToFin9]; omega

theorem f3sq_fin9_right (k : Fin 9) : f3sqToFin9 (fin9ToF3sq k) = k := by
  apply Fin.ext; dsimp [f3sqToFin9, fin9ToF3sq]; have := k.isLt; omega

/-- Bitmask representation of a fiber `F ⊆ 𝔽₃^2` as a 9-bit `Nat < 512`. -/
def fiberMask9 (F : (Fin 2 → Fin 3) → Bool) : Fin 512 :=
  ⟨((List.finRange 9).map (fun k => if F (fin9ToF3sq k) then 2 ^ k.val else 0)).sum, by
    have hle : ∀ l : List (Fin 9),
        (l.map (fun k => if F (fin9ToF3sq k) then 2 ^ k.val else 0)).sum ≤
        (l.map (fun k => 2 ^ k.val)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        cases F (fin9ToF3sq a)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact Nat.le_trans ih (Nat.le_add_left _ _)
        · simp only [↓reduceIte]
          exact Nat.add_le_add_left ih _
    have h511 : ((List.finRange 9).map (fun k : Fin 9 => 2 ^ k.val)).sum = 511 := by decide
    have := hle (List.finRange 9); omega⟩

def bitOn9 (mask : Nat) (k : Nat) : Bool := ((mask >>> k) &&& 1) == 1

def popcount9 (mask : Nat) : Nat :=
  ((List.finRange 9).filter (fun k => bitOn9 mask k.val)).length

private theorem bitOn9_eq_div_mod (m k : Nat) :
    bitOn9 m k = ((m / 2 ^ k) % 2 == 1) := by
  unfold bitOn9
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private theorem bitOn9_cons_zero (b : Bool) (x : Nat) :
    bitOn9 ((if b then 1 else 0) + 2 * x) 0 = b := by
  rw [bitOn9_eq_div_mod]; cases b <;> simp <;> omega

private theorem bitOn9_cons_succ (b : Bool) (x k : Nat) :
    bitOn9 ((if b then 1 else 0) + 2 * x) (k + 1) = bitOn9 x k := by
  rw [bitOn9_eq_div_mod, bitOn9_eq_div_mod]
  have hdiv : ((if b then 1 else 0) + 2 * x) / 2 ^ (k + 1) = x / 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
    have h2 : ((if b then 1 else 0) + 2 * x) / 2 = x := by cases b <;> simp <;> omega
    rw [h2]
  rw [hdiv]

theorem bitOn9_fiberMask9 (F : (Fin 2 → Fin 3) → Bool) (k : Fin 9) :
    bitOn9 (fiberMask9 F).val k.val = F (fin9ToF3sq k) := by
  have hfr9 : List.finRange 9 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := by decide
  have hite_mul : ∀ (b : Bool) (c a : Nat), c * (if b then a else 0) = if b then c * a else 0 := by
    intro b c a; cases b <;> simp
  have hval : (fiberMask9 F).val =
      (if F (fin9ToF3sq ⟨0, by decide⟩) then 1 else 0) + 2 *
      ((if F (fin9ToF3sq ⟨1, by decide⟩) then 1 else 0) + 2 *
      ((if F (fin9ToF3sq ⟨2, by decide⟩) then 1 else 0) + 2 *
      ((if F (fin9ToF3sq ⟨3, by decide⟩) then 1 else 0) + 2 *
      ((if F (fin9ToF3sq ⟨4, by decide⟩) then 1 else 0) + 2 *
      ((if F (fin9ToF3sq ⟨5, by decide⟩) then 1 else 0) + 2 *
      ((if F (fin9ToF3sq ⟨6, by decide⟩) then 1 else 0) + 2 *
      ((if F (fin9ToF3sq ⟨7, by decide⟩) then 1 else 0) + 2 *
      ((if F (fin9ToF3sq ⟨8, by decide⟩) then 1 else 0) + 2 * 0)))))))) := by
    unfold fiberMask9
    dsimp only
    rw [hfr9]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
               Nat.mul_add, hite_mul, Nat.mul_zero, Nat.add_zero]
  rw [hval]
  match k with
  | ⟨0, _⟩ => exact bitOn9_cons_zero _ _
  | ⟨1, _⟩ => rw [bitOn9_cons_succ]; exact bitOn9_cons_zero _ _
  | ⟨2, _⟩ => rw [bitOn9_cons_succ, bitOn9_cons_succ]; exact bitOn9_cons_zero _ _
  | ⟨3, _⟩ => rw [bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ]; exact bitOn9_cons_zero _ _
  | ⟨4, _⟩ => rw [bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ]; exact bitOn9_cons_zero _ _
  | ⟨5, _⟩ => rw [bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ]; exact bitOn9_cons_zero _ _
  | ⟨6, _⟩ => rw [bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ]; exact bitOn9_cons_zero _ _
  | ⟨7, _⟩ => rw [bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ]; exact bitOn9_cons_zero _ _
  | ⟨8, _⟩ => rw [bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ, bitOn9_cons_succ]; exact bitOn9_cons_zero _ _

theorem cardF3_2_eq_popcount9 (F : (Fin 2 → Fin 3) → Bool) :
    cardF3 2 F = popcount9 (fiberMask9 F).val := by
  unfold cardF3 popcount9
  have h1 : ((List.finRange 9).filter (fun k => bitOn9 (fiberMask9 F).val k.val)).length =
            ((List.finRange 9).filter (fun k => F (fin9ToF3sq k))).length := by
    congr 1
    exact List.filter_congr (fun k _ => by rw [bitOn9_fiberMask9])
  rw [h1]
  -- Explicit 9-element comparison between `allExps 3 2` and `(List.finRange 9).map fin9ToF3sq`!
  have hlist : allExps 3 2 = (List.finRange 9).map fin9ToF3sq := by
    decide
  rw [hlist, List.filter_map, List.length_map]
  rfl

/-- The 12 affine lines of `𝔽₃^2` (each is a triple `(a, b, c)` in `Fin 9` summing to `0` in `𝔽₃^2`). -/
def linesF3sq : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (0, 3, 6), (0, 4, 8), (0, 5, 7),
   (1, 3, 8), (1, 4, 7), (1, 5, 6), (2, 3, 7),
   (2, 4, 6), (2, 5, 8), (3, 4, 5), (6, 7, 8)]

theorem linesF3sq_valid :
    linesF3sq.all (fun l =>
      decide (l.1 < 9 ∧ l.2.1 < 9 ∧ l.2.2 < 9 ∧ l.1 ≠ l.2.1 ∧ l.2.1 ≠ l.2.2 ∧ l.1 ≠ l.2.2 ∧
        ∀ t : Fin 2, (fpAdd (fin9ToF3sq ⟨l.1 % 9, Nat.mod_lt _ (by decide)⟩ t)
                      (fpAdd (fin9ToF3sq ⟨l.2.1 % 9, Nat.mod_lt _ (by decide)⟩ t)
                             (fin9ToF3sq ⟨l.2.2 % 9, Nat.mod_lt _ (by decide)⟩ t))).val = 0)) = true := by
  decide

/-- Number of full lines (all 3 points) contained in a 9-bit mask `m`. -/
def lineCount9 (m : Nat) : Nat :=
  (linesF3sq.filter (fun l => bitOn9 m l.1 && bitOn9 m l.2.1 && bitOn9 m l.2.2)).length

/-- Exact minimum line-cost function `L₂(s)` of `𝔽₃^2`: `[0,0,0,0,0,1,2,5,8,12]`. -/
def lineCostF3sq : Nat → Nat
  | 0 | 1 | 2 | 3 | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 5
  | 8 => 8
  | _ => 12

private theorem lineCount9_ge_lineCost_chunked :
    (List.finRange 16).all (fun hi =>
      (List.finRange 32).all (fun lo =>
        let m := 32 * hi.val + lo.val
        decide (lineCostF3sq (popcount9 m) ≤ lineCount9 m))) = true := by
  decide

theorem lineCount9_ge_lineCost (m : Fin 512) :
    lineCostF3sq (popcount9 m.val) ≤ lineCount9 m.val := by
  let hi : Fin 16 := ⟨m.val / 32, by have := m.isLt; omega⟩
  let lo : Fin 32 := ⟨m.val % 32, Nat.mod_lt _ (by decide)⟩
  have h1 := List.all_eq_true.mp lineCount9_ge_lineCost_chunked hi (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 lo (List.mem_finRange _)
  have heq : 32 * hi.val + lo.val = m.val := by dsimp [hi, lo]; omega
  have hd := of_decide_eq_true h2
  rwa [heq] at hd

/-- Exact 1-line LP-dual certificate for `r_6((ℤ/6ℤ)^2) ≤ 25`:
    for every `s ≤ 9`, `3 * s ≤ 16 + L₂(s)` (tight at `s = 6, 7, 8`), so summing over
    4 fibers gives `3 * |A| ≤ 64 + 12 = 76 ⇒ |A| ≤ 25`! -/
theorem three_mul_le_16_add_lineCost (s : Nat) (hs : s ≤ 9) :
    3 * s ≤ 16 + lineCostF3sq s := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem sum4_le_one_of_pairwise (b0 b1 b2 b3 : Bool)
    (h01 : ¬(b0 = true ∧ b1 = true)) (h02 : ¬(b0 = true ∧ b2 = true)) (h03 : ¬(b0 = true ∧ b3 = true))
    (h12 : ¬(b1 = true ∧ b2 = true)) (h13 : ¬(b1 = true ∧ b3 = true)) (h23 : ¬(b2 = true ∧ b3 = true)) :
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) ≤ 1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at h01 h02 h03 h12 h13 h23 ⊢

private theorem filter4_sum_le_length {α : Type} (p0 p1 p2 p3 : α → Bool) (ls : List α)
    (h : ∀ l, l ∈ ls → (if p0 l then 1 else 0) + (if p1 l then 1 else 0) +
                       (if p2 l then 1 else 0) + (if p3 l then 1 else 0) ≤ 1) :
    (ls.filter p0).length + (ls.filter p1).length +
    (ls.filter p2).length + (ls.filter p3).length ≤ ls.length := by
  induction ls with
  | nil => simp
  | cons l t ih =>
    have hl := h l (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, List.length_cons]
    cases hp0 : p0 l <;> cases hp1 : p1 l <;> cases hp2 : p2 l <;> cases hp3 : p3 l <;>
    simp only [hp0, hp1, hp2, hp3, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hl ⊢ <;> omega

private theorem fin9_sum_zero_of_mod {a b c : Nat} (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (t : Fin 2)
    (h : (fpAdd (fin9ToF3sq ⟨a % 9, Nat.mod_lt _ (by decide)⟩ t)
         (fpAdd (fin9ToF3sq ⟨b % 9, Nat.mod_lt _ (by decide)⟩ t)
                (fin9ToF3sq ⟨c % 9, Nat.mod_lt _ (by decide)⟩ t))).val = 0) :
    (fpAdd (fin9ToF3sq ⟨a, ha⟩ t) (fpAdd (fin9ToF3sq ⟨b, hb⟩ t) (fin9ToF3sq ⟨c, hc⟩ t))).val = 0 := by
  have h1 : (⟨a % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = ⟨a, ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
  have h2 : (⟨b % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = ⟨b, hb⟩ := Fin.ext (Nat.mod_eq_of_lt hb)
  have h3 : (⟨c % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = ⟨c, hc⟩ := Fin.ext (Nat.mod_eq_of_lt hc)
  rwa [h1, h2, h3] at h

/-- Explicit 25-point witness (`[6, 6, 7, 6]`, masks `[504, 438, 351, 238]`) for `r_6((ℤ/6ℤ)^2) = 25`! -/
def witR6Z6sq (x : ZModVec 6 2) : Bool :=
  let ra := crt6To 2 x
  let k := (f3sqToFin9 ra.2).val
  match ra.1.val with
  | 0 => bitOn9 504 k
  | 1 => bitOn9 438 k
  | 2 => bitOn9 351 k
  | _ => bitOn9 238 k

/-- **CROWN CLOSURE 1 — EXACT PACH & PALINCZA (2022, THEOREM 1.2): `r_6((ℤ/6ℤ)^2) = 25`**
    First zero-Mathlib Lean 4 proof (ZERO `BTree`, ZERO `native_decide`, ZERO `Classical.choice`!),
    proved purely via the exact `𝔽₃^2` line-cost function `L₂(0..9) = [0,0,0,0,0,1,2,5,8,12]`! -/
theorem r6_z6_sq_exact :
    (∃ A : ZModVec 6 2 → Bool, IsProperKAPFree (by decide) 6 A ∧ cardZMod 6 2 A = 25) ∧
    (∀ A : ZModVec 6 2 → Bool, IsProperKAPFree (by decide) 6 A → cardZMod 6 2 A ≤ 25) := by
  constructor
  · -- Lower bound: explicit 25-point witness `witR6Z6sq`!
    refine ⟨witR6Z6sq, ?_, by decide⟩
    intro ⟨x, d, hmem, hdist⟩
    -- Project via CRT to 6-AP in `Fin 4 × 𝔽₃^2`: fibers `p0.1 ≠ p1.1` BOTH contain line `{p0.2, p1.2, p2.2}`!
    let p0 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 0 d))
    let p1 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 1 d))
    let p2 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 2 d))
    let p3 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 3 d))
    let p4 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 4 d))
    let p5 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 5 d))
    have hr02 : p2.1 = p0.1 := by dsimp only [p0, p2, crt6To]; apply congrArg (bitsToFin 2); funext t; apply Fin.ext; dsimp [zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have hr04 : p4.1 = p0.1 := by dsimp only [p0, p4, crt6To]; apply congrArg (bitsToFin 2); funext t; apply Fin.ext; dsimp [zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have hr13 : p3.1 = p1.1 := by dsimp only [p1, p3, crt6To]; apply congrArg (bitsToFin 2); funext t; apply Fin.ext; dsimp [zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have hr15 : p5.1 = p1.1 := by dsimp only [p1, p5, crt6To]; apply congrArg (bitsToFin 2); funext t; apply Fin.ext; dsimp [zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have ha03 : p3.2 = p0.2 := by funext t; apply Fin.ext; dsimp [p0, p3, crt6To, zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have ha14 : p4.2 = p1.2 := by funext t; apply Fin.ext; dsimp [p1, p4, crt6To, zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have ha25 : p5.2 = p2.2 := by funext t; apply Fin.ext; dsimp [p2, p5, crt6To, zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have hsum : ∀ t : Fin 2, (fpAdd (p0.2 t) (fpAdd (p1.2 t) (p2.2 t))).val = 0 := by
      intro t; dsimp [p0, p1, p2, crt6To, zmodAdd, zmodScale, fpAdd]; have := (x t).isLt; have := (d t).isLt; omega
    have hr_ne : p0.1 ≠ p1.1 := by
      intro heq; apply hdist ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
      have hcrt : crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 0 d)) =
                  crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 3 d)) :=
        Prod.ext (by rw [hr13, heq]) ha03.symm
      have := congrArg (crt6From 2) hcrt; rwa [crt6_left_inv, crt6_left_inv] at this
    have ha_ne : p0.2 ≠ p1.2 := by
      intro h01; apply hdist ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      have h12 := (f3_sum_zero_eq_dichotomy hsum).1 h01
      have hcrt : crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 0 d)) =
                  crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 2 d)) :=
        Prod.ext hr02.symm (h01.trans h12)
      have := congrArg (crt6From 2) hcrt; rwa [crt6_left_inv, crt6_left_inv] at this
    -- Direct finite check on the 4 witness masks `[504, 438, 351, 238]`: no two distinct fibers share a line!
    let wMask : Fin 4 → Nat := fun r => match r.val with | 0 => 504 | 1 => 438 | 2 => 351 | _ => 238
    have hno_shared_line :
        (List.finRange 4).all (fun r => (List.finRange 4).all (fun s =>
          decide (r = s) || (List.finRange 9).all (fun k0 => (List.finRange 9).all (fun k1 =>
            decide (k0 = k1) ||
            let k2 := (f3sqToFin9 (fun t => fpNeg (fpAdd (fin9ToF3sq k0 t) (fin9ToF3sq k1 t)))).val
            !(bitOn9 (wMask r) k0.val && bitOn9 (wMask r) k1.val && bitOn9 (wMask r) k2 &&
              bitOn9 (wMask s) k0.val && bitOn9 (wMask s) k1.val && bitOn9 (wMask s) k2))))) = true := by
      decide
    have hwf : ∀ r : Fin 4, ∀ a : Fin 2 → Fin 3,
        witR6Z6sq (crt6From 2 (r, a)) = bitOn9 (wMask r) (f3sqToFin9 a).val := by
      intro r a; unfold witR6Z6sq; rw [crt6_right_inv]; dsimp only [wMask]
      match r with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    have hm_of : ∀ (j : Fin 6), witR6Z6sq (crt6From 2 (crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) j.val d)))) = true :=
      fun j => by rw [crt6_left_inv]; exact hmem j
    have hr_0 : bitOn9 (wMask p0.1) (f3sqToFin9 p0.2).val = true := by rw [← hwf]; exact hm_of ⟨0, by decide⟩
    have hr_1 : bitOn9 (wMask p0.1) (f3sqToFin9 p1.2).val = true := by
      rw [← hwf, ← hr04, ← ha14]; exact hm_of ⟨4, by decide⟩
    have hr_2 : bitOn9 (wMask p0.1) (f3sqToFin9 p2.2).val = true := by
      rw [← hwf, ← hr02]; exact hm_of ⟨2, by decide⟩
    have hs_0 : bitOn9 (wMask p1.1) (f3sqToFin9 p0.2).val = true := by
      rw [← hwf, ← hr13, ← ha03]; exact hm_of ⟨3, by decide⟩
    have hs_1 : bitOn9 (wMask p1.1) (f3sqToFin9 p1.2).val = true := by
      rw [← hwf]; exact hm_of ⟨1, by decide⟩
    have hs_2 : bitOn9 (wMask p1.1) (f3sqToFin9 p2.2).val = true := by
      rw [← hwf, ← hr15, ← ha25]; exact hm_of ⟨5, by decide⟩
    have hstep2 := List.all_eq_true.mp (List.all_eq_true.mp hno_shared_line p0.1 (List.mem_finRange _)) p1.1 (List.mem_finRange _)
    simp only [hr_ne, decide_false, Bool.false_or] at hstep2
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hstep2 (f3sqToFin9 p0.2) (List.mem_finRange _)) (f3sqToFin9 p1.2) (List.mem_finRange _)
    have hk_ne : f3sqToFin9 p0.2 ≠ f3sqToFin9 p1.2 := fun h => ha_ne (by rw [← f3sq_fin9_left p0.2, h, f3sq_fin9_left])
    have hk2_eq : f3sqToFin9 (fun t => fpNeg (fpAdd (fin9ToF3sq (f3sqToFin9 p0.2) t) (fin9ToF3sq (f3sqToFin9 p1.2) t))) = f3sqToFin9 p2.2 := by
      congr 1; funext t; rw [f3sq_fin9_left, f3sq_fin9_left]; apply Fin.ext
      have ht := hsum t; dsimp only [fpAdd, fpNeg] at ht ⊢
      have := (p0.2 t).isLt; have := (p1.2 t).isLt; have := (p2.2 t).isLt; omega
    simp only [hk_ne, decide_false, Bool.false_or] at hchk
    rw [hk2_eq, hr_0, hr_1, hr_2, hs_0, hs_1, hs_2] at hchk
    simp at hchk
  · -- Upper bound: pure algebraic line-disjointness + `lineCount9_ge_lineCost` + `lineCost_knapsack_le_25`!
    intro A hfree
    have hblk := proper6APFree_z6_to_block 2 4 A hfree
    let F : Fin 4 → (Fin 2 → Fin 3) → Bool := fun r a => A (crt6From 2 (r, a))
    let m : Fin 4 → Fin 512 := fun r => fiberMask9 (F r)
    have hcard_tot : cardZMod 6 2 A =
        popcount9 (m ⟨0, by decide⟩).val + popcount9 (m ⟨1, by decide⟩).val +
        popcount9 (m ⟨2, by decide⟩).val + popcount9 (m ⟨3, by decide⟩).val := by
      rw [card_z6_eq_card_product, card_listA_eq_sum_fibers]
      have h0 : ∀ r : Fin 4, ((allExps 3 2).filter (fun a => F r a)).length = popcount9 (m r).val :=
        fun r => cardF3_2_eq_popcount9 (F r)
      have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
      rw [hfr4]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [h0, h0, h0, h0]; omega
    -- Each of the 12 lines lies in AT MOST ONE of the 4 fibers!
    have hline_disj : ∀ l : Nat × Nat × Nat, l ∈ linesF3sq →
        (if bitOn9 (m ⟨0, by decide⟩).val l.1 && bitOn9 (m ⟨0, by decide⟩).val l.2.1 && bitOn9 (m ⟨0, by decide⟩).val l.2.2 then 1 else 0) +
        (if bitOn9 (m ⟨1, by decide⟩).val l.1 && bitOn9 (m ⟨1, by decide⟩).val l.2.1 && bitOn9 (m ⟨1, by decide⟩).val l.2.2 then 1 else 0) +
        (if bitOn9 (m ⟨2, by decide⟩).val l.1 && bitOn9 (m ⟨2, by decide⟩).val l.2.1 && bitOn9 (m ⟨2, by decide⟩).val l.2.2 then 1 else 0) +
        (if bitOn9 (m ⟨3, by decide⟩).val l.1 && bitOn9 (m ⟨3, by decide⟩).val l.2.1 && bitOn9 (m ⟨3, by decide⟩).val l.2.2 then 1 else 0) ≤ 1 := by
      intro l hl
      have hv := of_decide_eq_true (List.all_eq_true.mp linesF3sq_valid l hl)
      have hno2 : ∀ r s : Fin 4, r ≠ s →
          ¬((bitOn9 (m r).val l.1 && bitOn9 (m r).val l.2.1 && bitOn9 (m r).val l.2.2) = true ∧
            (bitOn9 (m s).val l.1 && bitOn9 (m s).val l.2.1 && bitOn9 (m s).val l.2.2) = true) := by
        intro r s hrs ⟨hrl, hsl⟩
        have hrm := (Bool.and_eq_true _ _).mp hrl
        have hrm' := (Bool.and_eq_true _ _).mp hrm.1
        have hsm := (Bool.and_eq_true _ _).mp hsl
        have hsm' := (Bool.and_eq_true _ _).mp hsm.1
        have hr0 : F r (fin9ToF3sq ⟨l.1, hv.1⟩) = true := by rw [← bitOn9_fiberMask9 (F r) ⟨l.1, hv.1⟩]; exact hrm'.1
        have hr1 : F r (fin9ToF3sq ⟨l.2.1, hv.2.1⟩) = true := by rw [← bitOn9_fiberMask9 (F r) ⟨l.2.1, hv.2.1⟩]; exact hrm'.2
        have hr2 : F r (fin9ToF3sq ⟨l.2.2, hv.2.2.1⟩) = true := by rw [← bitOn9_fiberMask9 (F r) ⟨l.2.2, hv.2.2.1⟩]; exact hrm.2
        have hs0 : F s (fin9ToF3sq ⟨l.1, hv.1⟩) = true := by rw [← bitOn9_fiberMask9 (F s) ⟨l.1, hv.1⟩]; exact hsm'.1
        have hs1 : F s (fin9ToF3sq ⟨l.2.1, hv.2.1⟩) = true := by rw [← bitOn9_fiberMask9 (F s) ⟨l.2.1, hv.2.1⟩]; exact hsm'.2
        have hs2 : F s (fin9ToF3sq ⟨l.2.2, hv.2.2.1⟩) = true := by rw [← bitOn9_fiberMask9 (F s) ⟨l.2.2, hv.2.2.1⟩]; exact hsm.2
        have hsum : ∀ t : Fin 2, (fpAdd (fin9ToF3sq ⟨l.1, hv.1⟩ t) (fpAdd (fin9ToF3sq ⟨l.2.1, hv.2.1⟩ t) (fin9ToF3sq ⟨l.2.2, hv.2.2.1⟩ t))).val = 0 :=
          fun t => fin9_sum_zero_of_mod hv.1 hv.2.1 hv.2.2.1 t (hv.2.2.2.2.2.2 t)
        have hdiv : s.val / 4 = r.val / 4 := by rw [Nat.div_eq_of_lt s.isLt, Nat.div_eq_of_lt r.isLt]
        have heq := hblk r s _ _ _ hrs hdiv hsum hr0 hs1 hr2 hs0 hr1 hs2
        have hk01 : (⟨l.1, hv.1⟩ : Fin 9) = ⟨l.2.1, hv.2.1⟩ := by
          rw [← f3sq_fin9_right ⟨l.1, hv.1⟩, heq.1, f3sq_fin9_right]
        exact hv.2.2.2.1 (congrArg Fin.val hk01)
      exact sum4_le_one_of_pairwise _ _ _ _
        (hno2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
        (hno2 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
        (hno2 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))
        (hno2 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
        (hno2 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide))
        (hno2 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
    -- Sum `hline_disj` over all 12 lines in `linesF3sq`!
    have hsum_lines :
        lineCount9 (m ⟨0, by decide⟩).val + lineCount9 (m ⟨1, by decide⟩).val +
        lineCount9 (m ⟨2, by decide⟩).val + lineCount9 (m ⟨3, by decide⟩).val ≤ 12 :=
      filter4_sum_le_length _ _ _ _ linesF3sq hline_disj
    -- Apply `lineCount9_ge_lineCost` and `three_mul_le_16_add_lineCost` (`3 * |A| ≤ 64 + 12 = 76 ⇒ |A| ≤ 25`)!
    have hlc : ∀ r : Fin 4, lineCostF3sq (popcount9 (m r).val) ≤ lineCount9 (m r).val :=
      fun r => lineCount9_ge_lineCost (m r)
    have hpc_le : ∀ r : Fin 4, popcount9 (m r).val ≤ 9 := by
      intro r; unfold popcount9
      have h := List.length_filter_le (fun k : Fin 9 => bitOn9 (m r).val k.val) (List.finRange 9)
      simp only [List.length_finRange] at h; exact h
    have d0 := three_mul_le_16_add_lineCost _ (hpc_le ⟨0, by decide⟩)
    have d1 := three_mul_le_16_add_lineCost _ (hpc_le ⟨1, by decide⟩)
    have d2 := three_mul_le_16_add_lineCost _ (hpc_le ⟨2, by decide⟩)
    have d3 := three_mul_le_16_add_lineCost _ (hpc_le ⟨3, by decide⟩)
    have c0 := hlc ⟨0, by decide⟩; have c1 := hlc ⟨1, by decide⟩
    have c2 := hlc ⟨2, by decide⟩; have c3 := hlc ⟨3, by decide⟩
    rw [hcard_tot]; omega

/-! ### 5. CROWN CLOSURE 2 — EXACT `r_5((ℤ/6ℤ)^2) = 19` (ZERO `native_decide`) -/

/-- Exact 12-bit line-ownership mask (`Lmask9`) and ≥2-point line mask (`Pmask9`) of a 9-bit subset. -/
def maskOfLines (pred : (Nat × Nat × Nat) → Bool) : Nat :=
  (linesF3sq.zipIdx.map (fun li => if pred li.1 then 2 ^ li.2 else 0)).sum

def Lmask9 (m : Nat) : Nat :=
  maskOfLines (fun l => bitOn9 m l.1 && bitOn9 m l.2.1 && bitOn9 m l.2.2)

def Pmask9 (m : Nat) : Nat :=
  maskOfLines (fun l =>
    (bitOn9 m l.1 && bitOn9 m l.2.1) ||
    (bitOn9 m l.1 && bitOn9 m l.2.2) ||
    (bitOn9 m l.2.1 && bitOn9 m l.2.2))

/-- Two 9-bit fibers `m₁, m₂` are 5-AP-compatible iff neither contains a line meeting the other in ≥ 2 points! -/
def compat5 (m₁ m₂ : Nat) : Bool :=
  ((Lmask9 m₁ &&& Pmask9 m₂) == 0) && ((Lmask9 m₂ &&& Pmask9 m₁) == 0)

/-- Chunked (`16 × 32 = 512`, depth `≤ 32`) precomputed `(mask, popcount, Lmask, Pmask)` table for all 512 subsets of `𝔽₃^2`. -/
def precompChunk (hi : Fin 16) : List (Nat × Nat × Nat × Nat) :=
  (List.finRange 32).map (fun lo =>
    let m := 32 * hi.val + lo.val
    (m, popcount9 m, Lmask9 m, Pmask9 m))

def precompChunks16 : List (List (Nat × Nat × Nat × Nat)) :=
  (List.finRange 16).map precompChunk

def precompSize5 : List (Nat × Nat × Nat) :=
  (List.finRange 16).flatMap (fun hi =>
    ((List.finRange 32).filter (fun lo => decide (popcount9 (32 * hi.val + lo.val) = 5))).map
      (fun lo => let m := 32 * hi.val + lo.val; (m, Lmask9 m, Pmask9 m)))

def ordCompat5 (a b : Nat × Nat × Nat) : Bool :=
  decide (a.1 ≤ b.1) && ((a.2.1 &&& b.2.2) == 0) && ((b.2.1 &&& a.2.2) == 0)

/-- Fast pure-kernel 2-fiber pair sum lemma: if `compat5 m₁ m₂` and `|m₁| ≥ 5`, then `|m₁| + |m₂| ≤ 10`! -/
theorem compat5_pair_sum_le_10_table :
    precompChunks16.all (fun ch₁ =>
      (ch₁.filter (fun x => decide (5 ≤ x.2.1))).all (fun a =>
        precompChunks16.all (fun ch₂ =>
          ch₂.all (fun b =>
            !(((a.2.2.1 &&& b.2.2.2) == 0) && ((b.2.2.1 &&& a.2.2.2) == 0)) ||
            decide (a.2.1 + b.2.1 ≤ 10))))) = true := by
  decide

theorem compat5_pair_sum_le_10 (m₁ m₂ : Fin 512)
    (h5 : 5 ≤ popcount9 m₁.val) (hc : compat5 m₁.val m₂.val = true) :
    popcount9 m₁.val + popcount9 m₂.val ≤ 10 := by
  let hi₁ : Fin 16 := ⟨m₁.val / 32, by have := m₁.isLt; omega⟩
  let lo₁ : Fin 32 := ⟨m₁.val % 32, Nat.mod_lt _ (by decide)⟩
  let hi₂ : Fin 16 := ⟨m₂.val / 32, by have := m₂.isLt; omega⟩
  let lo₂ : Fin 32 := ⟨m₂.val % 32, Nat.mod_lt _ (by decide)⟩
  have heq₁ : 32 * hi₁.val + lo₁.val = m₁.val := by dsimp [hi₁, lo₁]; omega
  have heq₂ : 32 * hi₂.val + lo₂.val = m₂.val := by dsimp [hi₂, lo₂]; omega
  have hch₁ : precompChunk hi₁ ∈ precompChunks16 := List.mem_map.mpr ⟨hi₁, List.mem_finRange _, rfl⟩
  have hch₂ : precompChunk hi₂ ∈ precompChunks16 := List.mem_map.mpr ⟨hi₂, List.mem_finRange _, rfl⟩
  have ha_ch : (m₁.val, popcount9 m₁.val, Lmask9 m₁.val, Pmask9 m₁.val) ∈ precompChunk hi₁ :=
    List.mem_map.mpr ⟨lo₁, List.mem_finRange _, by dsimp only; rw [heq₁]⟩
  have hb_ch : (m₂.val, popcount9 m₂.val, Lmask9 m₂.val, Pmask9 m₂.val) ∈ precompChunk hi₂ :=
    List.mem_map.mpr ⟨lo₂, List.mem_finRange _, by dsimp only; rw [heq₂]⟩
  have ha_h : (m₁.val, popcount9 m₁.val, Lmask9 m₁.val, Pmask9 m₁.val) ∈
              (precompChunk hi₁).filter (fun x => decide (5 ≤ x.2.1)) :=
    List.mem_filter.mpr ⟨ha_ch, decide_eq_true h5⟩
  have s1 := List.all_eq_true.mp compat5_pair_sum_le_10_table _ hch₁
  have s2 := List.all_eq_true.mp s1 _ ha_h
  have s3 := List.all_eq_true.mp s2 _ hch₂
  have s4 := List.all_eq_true.mp s3 _ hb_ch
  unfold compat5 at hc
  dsimp only at s4
  rw [hc] at s4
  simp only [Bool.not_true, Bool.false_or] at s4
  exact of_decide_eq_true s4

/-- Fast pure-kernel 4-clique refutation: NO four mutually 5-AP-compatible 5-subsets of `𝔽₃^2` exist! -/
theorem no_four_compat5_size5_table :
    precompSize5.all (fun a =>
      let c₁ := precompSize5.filter (ordCompat5 a)
      c₁.all (fun b =>
        let c₂ := c₁.filter (ordCompat5 b)
        c₂.all (fun c =>
          c₂.all (fun d => !ordCompat5 c d)))) = true := by
  decide

theorem no_four_compat5_size5 (a b c d : Fin 512)
    (ha : popcount9 a.val = 5) (hb : popcount9 b.val = 5)
    (hc : popcount9 c.val = 5) (hd : popcount9 d.val = 5)
    (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) (hcd : c.val ≤ d.val)
    (c_ab : compat5 a.val b.val = true) (c_ac : compat5 a.val c.val = true) (c_ad : compat5 a.val d.val = true)
    (c_bc : compat5 b.val c.val = true) (c_bd : compat5 b.val d.val = true) (c_cd : compat5 c.val d.val = true) :
    False := by
  let ta := (a.val, Lmask9 a.val, Pmask9 a.val)
  let tb := (b.val, Lmask9 b.val, Pmask9 b.val)
  let tc := (c.val, Lmask9 c.val, Pmask9 c.val)
  let td := (d.val, Lmask9 d.val, Pmask9 d.val)
  have hmem5 : ∀ x : Fin 512, popcount9 x.val = 5 → (x.val, Lmask9 x.val, Pmask9 x.val) ∈ precompSize5 := by
    intro x hx
    let hi : Fin 16 := ⟨x.val / 32, by have := x.isLt; omega⟩
    let lo : Fin 32 := ⟨x.val % 32, Nat.mod_lt _ (by decide)⟩
    have heq : 32 * hi.val + lo.val = x.val := by dsimp [hi, lo]; omega
    exact List.mem_flatMap.mpr ⟨hi, List.mem_finRange _,
      List.mem_map.mpr ⟨lo, List.mem_filter.mpr ⟨List.mem_finRange _, by rw [heq]; exact decide_eq_true hx⟩,
        by dsimp only; rw [heq]⟩⟩
  have hpair_ok : ∀ u v : Fin 512, u.val ≤ v.val → compat5 u.val v.val = true →
      ordCompat5 (u.val, Lmask9 u.val, Pmask9 u.val) (v.val, Lmask9 v.val, Pmask9 v.val) = true := by
    intro u v huv hcv
    unfold compat5 at hcv
    unfold ordCompat5
    have hsplit := (Bool.and_eq_true _ _).mp hcv
    simp only [decide_eq_true huv, hsplit.1, hsplit.2, Bool.and_self]
  have s0 := List.all_eq_true.mp no_four_compat5_size5_table ta (hmem5 a ha)
  have htb1 : tb ∈ precompSize5.filter (ordCompat5 ta) := List.mem_filter.mpr ⟨hmem5 b hb, hpair_ok a b hab c_ab⟩
  have htc1 : tc ∈ precompSize5.filter (ordCompat5 ta) := List.mem_filter.mpr ⟨hmem5 c hc, hpair_ok a c (Nat.le_trans hab hbc) c_ac⟩
  have htd1 : td ∈ precompSize5.filter (ordCompat5 ta) := List.mem_filter.mpr ⟨hmem5 d hd, hpair_ok a d (Nat.le_trans (Nat.le_trans hab hbc) hcd) c_ad⟩
  have s1 := List.all_eq_true.mp s0 tb htb1
  have htc2 : tc ∈ (precompSize5.filter (ordCompat5 ta)).filter (ordCompat5 tb) := List.mem_filter.mpr ⟨htc1, hpair_ok b c hbc c_bc⟩
  have htd2 : td ∈ (precompSize5.filter (ordCompat5 ta)).filter (ordCompat5 tb) := List.mem_filter.mpr ⟨htd1, hpair_ok b d (Nat.le_trans hbc hcd) c_bd⟩
  have s2 := List.all_eq_true.mp s1 tc htc2
  have s3 := List.all_eq_true.mp s2 td htd2
  have hok_cd := hpair_ok c d hcd c_cd
  rw [hok_cd] at s3
  cases s3

/-- Explicit 19-point witness (`[5, 5, 5, 4]`, masks `[496, 286, 109, 51]`) for `r_5((ℤ/6ℤ)^2) = 19`! -/
def witR5Z6sq (x : ZModVec 6 2) : Bool :=
  let ra := crt6To 2 x
  let k := (f3sqToFin9 ra.2).val
  match ra.1.val with
  | 0 => bitOn9 496 k
  | 1 => bitOn9 286 k
  | 2 => bitOn9 109 k
  | _ => bitOn9 51 k

/-- Helper: `Block5APFree` on `Fin 4 × 𝔽₃^2` implies `compat5` for every distinct pair of fibers `r ≠ s`! -/
theorem block5APFree_implies_compat5 (A : ZModVec 6 2 → Bool)
    (hfree : IsProperKAPFree (by decide) 5 A)
    (r s : Fin 4) (hrs : r ≠ s) :
    compat5 (fiberMask9 (fun a => A (crt6From 2 (r, a)))).val
            (fiberMask9 (fun a => A (crt6From 2 (s, a)))).val = true := by
  have hblk := proper5APFree_z6_to_block 2 4 A hfree
  let Fr := fun a => A (crt6From 2 (r, a))
  let Fs := fun a => A (crt6From 2 (s, a))
  let mr := (fiberMask9 Fr).val
  let ms := (fiberMask9 Fs).val
  -- Helper: if `Lmask9 u &&& Pmask9 v ≠ 0`, some line `l ∈ linesF3sq` is full in `u` and has ≥ 2 pts in `v`!
  have hdisj_lp : ∀ (u v : Fin 4), u ≠ v →
      (Lmask9 (fiberMask9 (fun a => A (crt6From 2 (u, a)))).val &&&
       Pmask9 (fiberMask9 (fun a => A (crt6From 2 (v, a)))).val) = 0 := by
    intro u v huv
    let Fu := fun a => A (crt6From 2 (u, a))
    let Fv := fun a => A (crt6From 2 (v, a))
    let mu := (fiberMask9 Fu).val
    let mv := (fiberMask9 Fv).val
    -- Prove every line `l ∈ linesF3sq` cannot be simultaneously in `L(mu)` and `P(mv)`!
    have hno_line : ∀ l : Nat × Nat × Nat, l ∈ linesF3sq →
        ¬((bitOn9 mu l.1 && bitOn9 mu l.2.1 && bitOn9 mu l.2.2) = true ∧
          ((bitOn9 mv l.1 && bitOn9 mv l.2.1) || (bitOn9 mv l.1 && bitOn9 mv l.2.2) || (bitOn9 mv l.2.1 && bitOn9 mv l.2.2)) = true) := by
      intro l hl ⟨hlu, hpv⟩
      have hv := of_decide_eq_true (List.all_eq_true.mp linesF3sq_valid l hl)
      have hum := (Bool.and_eq_true _ _).mp hlu
      have hum' := (Bool.and_eq_true _ _).mp hum.1
      let a0 := fin9ToF3sq ⟨l.1, hv.1⟩
      let a1 := fin9ToF3sq ⟨l.2.1, hv.2.1⟩
      let a2 := fin9ToF3sq ⟨l.2.2, hv.2.2.1⟩
      have hu0 : Fu a0 = true := by rw [← bitOn9_fiberMask9 Fu ⟨l.1, hv.1⟩]; exact hum'.1
      have hu1 : Fu a1 = true := by rw [← bitOn9_fiberMask9 Fu ⟨l.2.1, hv.2.1⟩]; exact hum'.2
      have hu2 : Fu a2 = true := by rw [← bitOn9_fiberMask9 Fu ⟨l.2.2, hv.2.2.1⟩]; exact hum.2
      have hsum012 : ∀ t : Fin 2, (fpAdd (a0 t) (fpAdd (a1 t) (a2 t))).val = 0 :=
        fun t => fin9_sum_zero_of_mod hv.1 hv.2.1 hv.2.2.1 t (hv.2.2.2.2.2.2 t)
      have hdiv : v.val / 4 = u.val / 4 := by rw [Nat.div_eq_of_lt v.isLt, Nat.div_eq_of_lt u.isLt]
      have ha01_ne : a0 ≠ a1 := fun h => hv.2.2.2.1 (by have := congrArg (fun p => (f3sqToFin9 p).val) h; dsimp [a0, a1] at this; rw [f3sq_fin9_right, f3sq_fin9_right] at this; exact this)
      have ha02_ne : a0 ≠ a2 := fun h => hv.2.2.2.2.2.1 (by have := congrArg (fun p => (f3sqToFin9 p).val) h; dsimp [a0, a2] at this; rw [f3sq_fin9_right, f3sq_fin9_right] at this; exact this)
      have ha12_ne : a1 ≠ a2 := fun h => hv.2.2.2.2.1 (by have := congrArg (fun p => (f3sqToFin9 p).val) h; dsimp [a1, a2] at this; rw [f3sq_fin9_right, f3sq_fin9_right] at this; exact this)
      -- Split on which pair of `{a0, a1, a2}` lies in `Fv`!
      rcases Bool.or_eq_true _ _ |>.mp hpv with h01_02 | h12
      · rcases Bool.or_eq_true _ _ |>.mp h01_02 with h01 | h02
        · have hv0 : Fv a0 = true := by rw [← bitOn9_fiberMask9 Fv ⟨l.1, hv.1⟩]; exact ((Bool.and_eq_true _ _).mp h01).1
          have hv1 : Fv a1 = true := by rw [← bitOn9_fiberMask9 Fv ⟨l.2.1, hv.2.1⟩]; exact ((Bool.and_eq_true _ _).mp h01).2
          exact ha01_ne (hblk u v a0 a1 a2 huv hdiv hsum012 hu0 hv1 hu2 hv0 hu1).1
        · have hv0 : Fv a0 = true := by rw [← bitOn9_fiberMask9 Fv ⟨l.1, hv.1⟩]; exact ((Bool.and_eq_true _ _).mp h02).1
          have hv2 : Fv a2 = true := by rw [← bitOn9_fiberMask9 Fv ⟨l.2.2, hv.2.2.1⟩]; exact ((Bool.and_eq_true _ _).mp h02).2
          have hsum021 : ∀ t : Fin 2, (fpAdd (a0 t) (fpAdd (a2 t) (a1 t))).val = 0 := by
            intro t; have ht := hsum012 t; dsimp only [fpAdd] at ht ⊢; omega
          exact ha02_ne (hblk u v a0 a2 a1 huv hdiv hsum021 hu0 hv2 hu1 hv0 hu2).1
      · have hv1 : Fv a1 = true := by rw [← bitOn9_fiberMask9 Fv ⟨l.2.1, hv.2.1⟩]; exact ((Bool.and_eq_true _ _).mp h12).1
        have hv2 : Fv a2 = true := by rw [← bitOn9_fiberMask9 Fv ⟨l.2.2, hv.2.2.1⟩]; exact ((Bool.and_eq_true _ _).mp h12).2
        have hsum120 : ∀ t : Fin 2, (fpAdd (a1 t) (fpAdd (a2 t) (a0 t))).val = 0 := by
          intro t; have ht := hsum012 t; dsimp only [fpAdd] at ht ⊢; omega
        exact ha12_ne (hblk u v a1 a2 a0 huv hdiv hsum120 hu1 hv2 hu0 hv1 hu2).1
    -- Since no bit index `i ∈ 0..11` has both `L(mu)` and `P(mv)` set, their bitwise AND is 0!
    have hbit_and : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
                       c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Bool),
        !(b0 && c0) → !(b1 && c1) → !(b2 && c2) → !(b3 && c3) →
        !(b4 && c4) → !(b5 && c5) → !(b6 && c6) → !(b7 && c7) →
        !(b8 && c8) → !(b9 && c9) → !(b10 && c10) → !(b11 && c11) →
        ((if b0 then 1 else 0) + ((if b1 then 2 else 0) + ((if b2 then 4 else 0) + ((if b3 then 8 else 0) +
         ((if b4 then 16 else 0) + ((if b5 then 32 else 0) + ((if b6 then 64 else 0) + ((if b7 then 128 else 0) +
         ((if b8 then 256 else 0) + ((if b9 then 512 else 0) + ((if b10 then 1024 else 0) + (if b11 then 2048 else 0)))))))))))) &&&
        ((if c0 then 1 else 0) + ((if c1 then 2 else 0) + ((if c2 then 4 else 0) + ((if c3 then 8 else 0) +
         ((if c4 then 16 else 0) + ((if c5 then 32 else 0) + ((if c6 then 64 else 0) + ((if c7 then 128 else 0) +
         ((if c8 then 256 else 0) + ((if c9 then 512 else 0) + ((if c10 then 1024 else 0) + (if c11 then 2048 else 0)))))))))))) = 0 := by
      have hand_step : ∀ (x y : Nat) (b c : Bool),
          !(b && c) → (x &&& y = 0) →
          ((if b then 1 else 0) + 2 * x) &&& ((if c then 1 else 0) + 2 * y) = 0 := by
        intro x y b c hbc hxy
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.zero_testBit]
        cases i with
        | zero =>
          cases b <;> cases c <;> simp at hbc ⊢ <;> omega
        | succ j =>
          have h1 : ((if b then 1 else 0) + 2 * x) / 2 = x := by cases b <;> simp <;> omega
          have h2 : ((if c then 1 else 0) + 2 * y) / 2 = y := by cases c <;> simp <;> omega
          rw [Nat.testBit_succ, Nat.testBit_succ, h1, h2]
          have hxy_j := congrArg (fun z => z.testBit j) hxy
          rw [Nat.testBit_and, Nat.zero_testBit] at hxy_j
          exact hxy_j
      have hite_mul : ∀ (b : Bool) (c a : Nat), c * (if b then a else 0) = if b then c * a else 0 := by
        intro b c a; cases b <;> simp
      intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
            h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      have r11 := hand_step 0 0 b11 c11 h11 rfl
      have r10 := hand_step _ _ b10 c10 h10 r11
      have r9  := hand_step _ _ b9  c9  h9  r10
      have r8  := hand_step _ _ b8  c8  h8  r9
      have r7  := hand_step _ _ b7  c7  h7  r8
      have r6  := hand_step _ _ b6  c6  h6  r7
      have r5  := hand_step _ _ b5  c5  h5  r6
      have r4  := hand_step _ _ b4  c4  h4  r5
      have r3  := hand_step _ _ b3  c3  h3  r4
      have r2  := hand_step _ _ b2  c2  h2  r3
      have r1  := hand_step _ _ b1  c1  h1  r2
      have r0  := hand_step _ _ b0  c0  h0  r1
      have hL : (if b0 then 1 else 0) + 2 * ((if b1 then 1 else 0) + 2 * ((if b2 then 1 else 0) + 2 * ((if b3 then 1 else 0) + 2 * ((if b4 then 1 else 0) + 2 * ((if b5 then 1 else 0) + 2 * ((if b6 then 1 else 0) + 2 * ((if b7 then 1 else 0) + 2 * ((if b8 then 1 else 0) + 2 * ((if b9 then 1 else 0) + 2 * ((if b10 then 1 else 0) + 2 * ((if b11 then 1 else 0) + 2 * 0))))))))))) =
                (if b0 then 1 else 0) + ((if b1 then 2 else 0) + ((if b2 then 4 else 0) + ((if b3 then 8 else 0) +
                ((if b4 then 16 else 0) + ((if b5 then 32 else 0) + ((if b6 then 64 else 0) + ((if b7 then 128 else 0) +
                ((if b8 then 256 else 0) + ((if b9 then 512 else 0) + ((if b10 then 1024 else 0) + (if b11 then 2048 else 0))))))))))) := by
        simp only [Nat.mul_add, hite_mul, Nat.mul_zero, Nat.add_zero]
      have hR : (if c0 then 1 else 0) + 2 * ((if c1 then 1 else 0) + 2 * ((if c2 then 1 else 0) + 2 * ((if c3 then 1 else 0) + 2 * ((if c4 then 1 else 0) + 2 * ((if c5 then 1 else 0) + 2 * ((if c6 then 1 else 0) + 2 * ((if c7 then 1 else 0) + 2 * ((if c8 then 1 else 0) + 2 * ((if c9 then 1 else 0) + 2 * ((if c10 then 1 else 0) + 2 * ((if c11 then 1 else 0) + 2 * 0))))))))))) =
                (if c0 then 1 else 0) + ((if c1 then 2 else 0) + ((if c2 then 4 else 0) + ((if c3 then 8 else 0) +
                ((if c4 then 16 else 0) + ((if c5 then 32 else 0) + ((if c6 then 64 else 0) + ((if c7 then 128 else 0) +
                ((if c8 then 256 else 0) + ((if c9 then 512 else 0) + ((if c10 then 1024 else 0) + (if c11 then 2048 else 0))))))))))) := by
        simp only [Nat.mul_add, hite_mul, Nat.mul_zero, Nat.add_zero]
      rw [← hL, ← hR]; exact r0
    have hneg_and : ∀ {b c : Bool}, ¬(b = true ∧ c = true) → !(b && c) = true := by
      intro b c h; cases b <;> cases c <;> simp at h ⊢
    have hzip : linesF3sq.zipIdx =
        [((0, 1, 2), 0), ((0, 3, 6), 1), ((0, 4, 8), 2), ((0, 5, 7), 3),
         ((1, 3, 8), 4), ((1, 4, 7), 5), ((1, 5, 6), 6), ((2, 3, 7), 7),
         ((2, 4, 6), 8), ((2, 5, 8), 9), ((3, 4, 5), 10), ((6, 7, 8), 11)] := by decide
    unfold Lmask9 Pmask9 maskOfLines
    rw [hzip]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact hbit_and _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hneg_and (hno_line (0, 1, 2) (by decide)))
      (hneg_and (hno_line (0, 3, 6) (by decide)))
      (hneg_and (hno_line (0, 4, 8) (by decide)))
      (hneg_and (hno_line (0, 5, 7) (by decide)))
      (hneg_and (hno_line (1, 3, 8) (by decide)))
      (hneg_and (hno_line (1, 4, 7) (by decide)))
      (hneg_and (hno_line (1, 5, 6) (by decide)))
      (hneg_and (hno_line (2, 3, 7) (by decide)))
      (hneg_and (hno_line (2, 4, 6) (by decide)))
      (hneg_and (hno_line (2, 5, 8) (by decide)))
      (hneg_and (hno_line (3, 4, 5) (by decide)))
      (hneg_and (hno_line (6, 7, 8) (by decide)))
  unfold compat5
  rw [hdisj_lp r s hrs, hdisj_lp s r hrs.symm]
  rfl

/-- **CROWN CLOSURE 2 — EXACT NEW COMPOSITE EXTREMAL `r_5((ℤ/6ℤ)^2) = 19`**
    (Zero `native_decide`, zero `Classical.choice`, zero `sorry`!):
    - Explicit 19-point witness `witR5Z6sq` (`[5, 5, 5, 4]`),
    - Pure-kernel upper bound `≤ 19` via `compat5_pair_sum_le_10` + `no_four_compat5_size5`! -/
theorem r5_z6_sq_exact :
    (∃ A : ZModVec 6 2 → Bool, IsProperKAPFree (by decide) 5 A ∧ cardZMod 6 2 A = 19) ∧
    (∀ A : ZModVec 6 2 → Bool, IsProperKAPFree (by decide) 5 A → cardZMod 6 2 A ≤ 19) := by
  constructor
  · refine ⟨witR5Z6sq, ?_, by decide⟩
    intro ⟨x, d, hmem, hdist⟩
    let p0 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 0 d))
    let p1 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 1 d))
    let p2 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 2 d))
    let p3 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 3 d))
    let p4 := crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 4 d))
    have hr02 : p2.1 = p0.1 := by dsimp only [p0, p2, crt6To]; apply congrArg (bitsToFin 2); funext t; apply Fin.ext; dsimp [zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have hr04 : p4.1 = p0.1 := by dsimp only [p0, p4, crt6To]; apply congrArg (bitsToFin 2); funext t; apply Fin.ext; dsimp [zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have hr13 : p3.1 = p1.1 := by dsimp only [p1, p3, crt6To]; apply congrArg (bitsToFin 2); funext t; apply Fin.ext; dsimp [zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have ha03 : p3.2 = p0.2 := by funext t; apply Fin.ext; dsimp [p0, p3, crt6To, zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have ha14 : p4.2 = p1.2 := by funext t; apply Fin.ext; dsimp [p1, p4, crt6To, zmodAdd, zmodScale]; have := (x t).isLt; have := (d t).isLt; omega
    have hsum : ∀ t : Fin 2, (fpAdd (p0.2 t) (fpAdd (p1.2 t) (p2.2 t))).val = 0 := by
      intro t; dsimp [p0, p1, p2, crt6To, zmodAdd, zmodScale, fpAdd]; have := (x t).isLt; have := (d t).isLt; omega
    have hr_ne : p0.1 ≠ p1.1 := by
      intro heq; apply hdist ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
      have hcrt : crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 0 d)) =
                  crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 3 d)) :=
        Prod.ext (by rw [hr13, heq]) ha03.symm
      have := congrArg (crt6From 2) hcrt; rwa [crt6_left_inv, crt6_left_inv] at this
    have ha_ne : p0.2 ≠ p1.2 := by
      intro h01; apply hdist ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      have h12 := (f3_sum_zero_eq_dichotomy hsum).1 h01
      have hcrt : crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 0 d)) =
                  crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) 2 d)) :=
        Prod.ext hr02.symm (h01.trans h12)
      have := congrArg (crt6From 2) hcrt; rwa [crt6_left_inv, crt6_left_inv] at this
    let wMask : Fin 4 → Nat := fun r => match r.val with | 0 => 496 | 1 => 286 | 2 => 109 | _ => 51
    have hno_5ap :
        (List.finRange 4).all (fun r => (List.finRange 4).all (fun s =>
          decide (r = s) || (List.finRange 9).all (fun k0 => (List.finRange 9).all (fun k1 =>
            decide (k0 = k1) ||
            let k2 := (f3sqToFin9 (fun t => fpNeg (fpAdd (fin9ToF3sq k0 t) (fin9ToF3sq k1 t)))).val
            !(bitOn9 (wMask r) k0.val && bitOn9 (wMask r) k1.val && bitOn9 (wMask r) k2 &&
              bitOn9 (wMask s) k0.val && bitOn9 (wMask s) k1.val))))) = true := by
      decide
    have hwf : ∀ r : Fin 4, ∀ a : Fin 2 → Fin 3,
        witR5Z6sq (crt6From 2 (r, a)) = bitOn9 (wMask r) (f3sqToFin9 a).val := by
      intro r a; unfold witR5Z6sq; rw [crt6_right_inv]; dsimp only [wMask]
      match r with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    have hm_of : ∀ (j : Fin 5), witR5Z6sq (crt6From 2 (crt6To 2 (zmodAdd (by decide) x (zmodScale (by decide) j.val d)))) = true :=
      fun j => by rw [crt6_left_inv]; exact hmem j
    have hr_0 : bitOn9 (wMask p0.1) (f3sqToFin9 p0.2).val = true := by rw [← hwf]; exact hm_of ⟨0, by decide⟩
    have hr_1 : bitOn9 (wMask p0.1) (f3sqToFin9 p1.2).val = true := by rw [← hwf, ← hr04, ← ha14]; exact hm_of ⟨4, by decide⟩
    have hr_2 : bitOn9 (wMask p0.1) (f3sqToFin9 p2.2).val = true := by rw [← hwf, ← hr02]; exact hm_of ⟨2, by decide⟩
    have hs_0 : bitOn9 (wMask p1.1) (f3sqToFin9 p0.2).val = true := by rw [← hwf, ← hr13, ← ha03]; exact hm_of ⟨3, by decide⟩
    have hs_1 : bitOn9 (wMask p1.1) (f3sqToFin9 p1.2).val = true := by rw [← hwf]; exact hm_of ⟨1, by decide⟩
    have hstep2 := List.all_eq_true.mp (List.all_eq_true.mp hno_5ap p0.1 (List.mem_finRange _)) p1.1 (List.mem_finRange _)
    simp only [hr_ne, decide_false, Bool.false_or] at hstep2
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hstep2 (f3sqToFin9 p0.2) (List.mem_finRange _)) (f3sqToFin9 p1.2) (List.mem_finRange _)
    have hk_ne : f3sqToFin9 p0.2 ≠ f3sqToFin9 p1.2 := fun h => ha_ne (by rw [← f3sq_fin9_left p0.2, h, f3sq_fin9_left])
    have hk2_eq : f3sqToFin9 (fun t => fpNeg (fpAdd (fin9ToF3sq (f3sqToFin9 p0.2) t) (fin9ToF3sq (f3sqToFin9 p1.2) t))) = f3sqToFin9 p2.2 := by
      congr 1; funext t; rw [f3sq_fin9_left, f3sq_fin9_left]; apply Fin.ext
      have ht := hsum t; dsimp only [fpAdd, fpNeg] at ht ⊢
      have := (p0.2 t).isLt; have := (p1.2 t).isLt; have := (p2.2 t).isLt; omega
    simp only [hk_ne, decide_false, Bool.false_or] at hchk
    rw [hk2_eq, hr_0, hr_1, hr_2, hs_0, hs_1] at hchk
    simp at hchk
  · -- Upper bound: `≤ 19`!
    intro A hfree
    let F : Fin 4 → (Fin 2 → Fin 3) → Bool := fun r a => A (crt6From 2 (r, a))
    let m : Fin 4 → Fin 512 := fun r => fiberMask9 (F r)
    have hcard_tot : cardZMod 6 2 A =
        popcount9 (m ⟨0, by decide⟩).val + popcount9 (m ⟨1, by decide⟩).val +
        popcount9 (m ⟨2, by decide⟩).val + popcount9 (m ⟨3, by decide⟩).val := by
      rw [card_z6_eq_card_product, card_listA_eq_sum_fibers]
      have h0 : ∀ r : Fin 4, ((allExps 3 2).filter (fun a => F r a)).length = popcount9 (m r).val :=
        fun r => cardF3_2_eq_popcount9 (F r)
      have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
      rw [hfr4]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [h0, h0, h0, h0]; omega
    have hcompat : ∀ r s : Fin 4, r ≠ s → compat5 (m r).val (m s).val = true :=
      fun r s hrs => block5APFree_implies_compat5 A hfree r s hrs
    have hpair10 : ∀ r s : Fin 4, r ≠ s → 5 ≤ popcount9 (m r).val →
        popcount9 (m r).val + popcount9 (m s).val ≤ 10 :=
      fun r s hrs h5 => compat5_pair_sum_le_10 (m r) (m s) h5 (hcompat r s hrs)
    -- Case 1: some fiber has size `≥ 6` ⇒ every other fiber has size `≤ 10 - s ≤ 4`, so total `≤ s + 3*(10 - s) = 30 - 2s ≤ 18`!
    by_cases hge6 : 6 ≤ popcount9 (m ⟨0, by decide⟩).val ∨ 6 ≤ popcount9 (m ⟨1, by decide⟩).val ∨
                    6 ≤ popcount9 (m ⟨2, by decide⟩).val ∨ 6 ≤ popcount9 (m ⟨3, by decide⟩).val
    · rw [hcard_tot]
      rcases hge6 with h0 | h1 | h2 | h3
      · have p1 := hpair10 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by omega)
        have p2 := hpair10 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by omega)
        have p3 := hpair10 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) (by omega); omega
      · have p0 := hpair10 ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by omega)
        have p2 := hpair10 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by omega)
        have p3 := hpair10 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by omega); omega
      · have p0 := hpair10 ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by omega)
        have p1 := hpair10 ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide) (by omega)
        have p3 := hpair10 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by omega); omega
      · have p0 := hpair10 ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by omega)
        have p1 := hpair10 ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) (by omega)
        have p2 := hpair10 ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide) (by omega); omega
    · -- Case 2: all 4 fibers have size `≤ 5`! If sum `≥ 20`, ALL 4 have size `= 5`, contradicting `no_four_compat5_size5`!
      rw [hcard_tot]
      by_cases hle19 : popcount9 (m ⟨0, by decide⟩).val + popcount9 (m ⟨1, by decide⟩).val +
                       popcount9 (m ⟨2, by decide⟩).val + popcount9 (m ⟨3, by decide⟩).val ≤ 19
      · exact hle19
      · exfalso
        have hs0 : popcount9 (m ⟨0, by decide⟩).val = 5 := by omega
        have hs1 : popcount9 (m ⟨1, by decide⟩).val = 5 := by omega
        have hs2 : popcount9 (m ⟨2, by decide⟩).val = 5 := by omega
        have hs3 : popcount9 (m ⟨3, by decide⟩).val = 5 := by omega
        -- Sort the 4 indices `{0, 1, 2, 3}` by `m r` value so `a ≤ b ≤ c ≤ d` (all pairwise compatible)!
        have hcompat_sym : ∀ u v : Fin 512, compat5 u.val v.val = true → compat5 v.val u.val = true := by
          intro u v h; unfold compat5 at h ⊢
          have hp := (Bool.and_eq_true _ _).mp h
          rw [hp.1, hp.2]; rfl
        have hno_quad := no_four_compat5_size5
        -- Apply sorting network (5 comparisons) on `(m 0, m 1, m 2, m 3)` preserving pairwise `compat5` and `popcount9 = 5`!
        let P := fun (w x y z : Fin 512) =>
          popcount9 w.val = 5 ∧ popcount9 x.val = 5 ∧ popcount9 y.val = 5 ∧ popcount9 z.val = 5 ∧
          compat5 w.val x.val = true ∧ compat5 w.val y.val = true ∧ compat5 w.val z.val = true ∧
          compat5 x.val y.val = true ∧ compat5 x.val z.val = true ∧ compat5 y.val z.val = true
        have hinit : P (m ⟨0, by decide⟩) (m ⟨1, by decide⟩) (m ⟨2, by decide⟩) (m ⟨3, by decide⟩) :=
          ⟨hs0, hs1, hs2, hs3,
           hcompat ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
           hcompat ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
           hcompat ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide),
           hcompat ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
           hcompat ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide),
           hcompat ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)⟩
        have hswap12 : ∀ w x y z, P w x y z → P x w y z :=
          fun w x y z h => ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1,
            hcompat_sym _ _ h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
        have hswap23 : ∀ w x y z, P w x y z → P w y x z :=
          fun w x y z h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1,
            h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1,
            hcompat_sym _ _ h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.1⟩
        have hswap34 : ∀ w x y z, P w x y z → P w x z y :=
          fun w x y z h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1,
            h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, hcompat_sym _ _ h.2.2.2.2.2.2.2.2.2⟩
        -- Sort (0,1), (2,3), (0,2), (1,3), (1,2) → sorted!
        have s1 : ∃ w x y z, P w x y z ∧ w.val ≤ x.val := by
          by_cases h : (m ⟨0, by decide⟩).val ≤ (m ⟨1, by decide⟩).val
          · exact ⟨_, _, _, _, hinit, h⟩
          · exact ⟨_, _, _, _, hswap12 _ _ _ _ hinit, by omega⟩
        rcases s1 with ⟨w1, x1, y1, z1, hP1, hle1⟩
        have s2 : ∃ w x y z, P w x y z ∧ w.val ≤ x.val ∧ y.val ≤ z.val := by
          by_cases h : y1.val ≤ z1.val
          · exact ⟨w1, x1, y1, z1, hP1, hle1, h⟩
          · exact ⟨w1, x1, z1, y1, hswap34 _ _ _ _ hP1, hle1, by omega⟩
        rcases s2 with ⟨w2, x2, y2, z2, hP2, hle2a, hle2b⟩
        have s3 : ∃ w x y z, P w x y z ∧ w.val ≤ x.val ∧ w.val ≤ y.val ∧ w.val ≤ z.val := by
          by_cases h : w2.val ≤ y2.val
          · exact ⟨w2, x2, y2, z2, hP2, hle2a, h, Nat.le_trans h hle2b⟩
          · exact ⟨y2, z2, w2, x2, hswap23 _ _ _ _ (hswap34 _ _ _ _ (hswap12 _ _ _ _ (hswap23 _ _ _ _ hP2))),
                   hle2b, by omega, by omega⟩
        rcases s3 with ⟨a, b1, c1, d1, hP3, hab1, hac1, had1⟩
        have s4 : ∃ b c d, P a b c d ∧ a.val ≤ b.val ∧ a.val ≤ c.val ∧ a.val ≤ d.val ∧ b.val ≤ c.val := by
          by_cases h : b1.val ≤ c1.val
          · exact ⟨b1, c1, d1, hP3, hab1, hac1, had1, h⟩
          · exact ⟨c1, b1, d1, hswap23 _ _ _ _ hP3, hac1, hab1, had1, by omega⟩
        rcases s4 with ⟨b2, c2, d2, hP4, hab2, hac2, had2, hbc2⟩
        have s5 : ∃ b c d, P a b c d ∧ a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val := by
          by_cases h1 : c2.val ≤ d2.val
          · exact ⟨b2, c2, d2, hP4, hab2, hbc2, h1⟩
          · by_cases h2 : b2.val ≤ d2.val
            · exact ⟨b2, d2, c2, hswap34 _ _ _ _ hP4, hab2, h2, by omega⟩
            · exact ⟨d2, b2, c2, hswap23 _ _ _ _ (hswap34 _ _ _ _ hP4), had2, by omega, hbc2⟩
        rcases s5 with ⟨b, c, d, hP5, hab, hbc, hcd⟩
        exact hno_quad a b c d hP5.1 hP5.2.1 hP5.2.2.1 hP5.2.2.2.1 hab hbc hcd
          hP5.2.2.2.2.1 hP5.2.2.2.2.2.1 hP5.2.2.2.2.2.2.1
          hP5.2.2.2.2.2.2.2.1 hP5.2.2.2.2.2.2.2.2.1 hP5.2.2.2.2.2.2.2.2.2

end CosetDerangementZ6.ComplementCapAndExtremals
