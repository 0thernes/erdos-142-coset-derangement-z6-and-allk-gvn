/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.
THE COSET-DERANGEMENT ASYMMETRIC SLICE-RANK ENGINE:
1. Unified weighted-coupling slice-rank master theorem (`weighted_srank_master`).
2. Exact CRT isomorphism `(ℤ/6ℤ)^n ≅ 𝔽₂^n × 𝔽₃^n` and exact characterizations of proper
   4-APs, 5-APs, and 6-APs in `(ℤ/6ℤ)^n`, unbalanced `𝔽₂^m × 𝔽₃^n`, arbitrary
   2-torsion groups `G × 𝔽₃^n` (abelian or non-abelian), and all moduli `6t`.
3. Master asymmetric slice-rank theorems for:
   - `r_4((ℤ/6ℤ)^n)` (1 heavy, 2 light → continuous base `5.617565^n`),
   - `r_5((ℤ/6ℤ)^n)` (2 heavy, 1 light → continuous base `5.693879^n`),
   - `r_6((ℤ/6ℤ)^n)` (3 heavy → elementary zero-Fox–Lovász bound `5.749892^n`),
   - odd-step 3-AP-free subsets of `(ℤ/(2p)ℤ)^n` for EVERY odd prime `p ≥ 3`.
Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/
import CosetDerangementZ6.BlockDerangement

namespace CosetDerangementZ6.Z6AsymmetricBound

open CosetDerangementZ6.FpSliceRank
open CosetDerangementZ6.BlockDerangement

/-! ### 1. Product-Index Kronecker Helpers & Unified Weighted Slice-Rank Master Theorem -/

/-- Pack `(i : Fin A, j : Fin B)` bijectively into `Fin (A * B)`. -/
def packFin {A B : Nat} (i : Fin A) (j : Fin B) : Fin (A * B) :=
  ⟨i.val * B + j.val, by
    have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    calc i.val * B + j.val
        < i.val * B + B := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * B := by rw [Nat.succ_mul]
      _ ≤ A * B := Nat.mul_le_mul_right B i.isLt⟩

def unpackFst {A B : Nat} (hB : 0 < B) (k : Fin (A * B)) : Fin A :=
  ⟨k.val / B, (Nat.div_lt_iff_lt_mul hB).mpr k.isLt⟩

def unpackSnd {A B : Nat} (hB : 0 < B) (k : Fin (A * B)) : Fin B :=
  ⟨k.val % B, Nat.mod_lt _ hB⟩

theorem sumFp_prod_eq {p : Nat} (hpos : 0 < p) (A B : Nat) (f : Fin A → Fin B → Fin p) :
    sumFp hpos A (fun i => sumFp hpos B (fun j => f i j)) =
    sumFp hpos (A * B) (fun k =>
      if hB : 0 < B then f (unpackFst hB k) (unpackSnd hB k) else fpZero p hpos) := by
  by_cases hB : 0 < B
  · induction A with
    | zero =>
      let e0 : Fin 0 → Fin (0 * B) := fun x => Fin.elim0 x
      let i0 : Fin (0 * B) → Fin 0 := fun x => ⟨x.val, by have := x.isLt; simp at this⟩
      rw [← sumFp_bij hpos e0 i0 (fun x => Fin.elim0 x) (fun x => by have := x.isLt; simp at this)]
      rfl
    | succ A ih =>
      rw [sumFp_succ]
      have hmul : (A + 1) * B = B + A * B := by rw [Nat.succ_mul, Nat.add_comm]
      have hsplit : ∀ (m k : Nat) (g : Fin (m + k) → Fin p),
          sumFp hpos (m + k) g =
          fpAdd (sumFp hpos m (fun j => g ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m k)⟩))
                (sumFp hpos k (fun r => g ⟨m + r.val, Nat.add_lt_add_left r.isLt m⟩)) := by
        intro m k g
        induction m with
        | zero =>
          rw [show sumFp hpos 0 _ = fpZero p hpos from rfl, fpZero_add]
          let e0 : Fin k → Fin (0 + k) := fun r => ⟨0 + r.val, Nat.add_lt_add_left r.isLt 0⟩
          let i0 : Fin (0 + k) → Fin k := fun r => ⟨r.val, by omega⟩
          have he : ∀ r : Fin k, i0 (e0 r) = r := fun r => by apply Fin.ext; simp [e0, i0]
          have hi : ∀ r : Fin (0 + k), e0 (i0 r) = r := fun r => by apply Fin.ext; simp [e0, i0]
          exact (sumFp_bij hpos e0 i0 he hi g).symm
        | succ m ihm =>
          let cast1 : Fin ((m + k) + 1) → Fin ((m + 1) + k) := fun t => ⟨t.val, by omega⟩
          let cast2 : Fin ((m + 1) + k) → Fin ((m + k) + 1) := fun t => ⟨t.val, by omega⟩
          rw [← sumFp_bij hpos cast1 cast2 (fun _ => rfl) (fun _ => rfl) g]
          rw [sumFp_succ]
          have hcast_succ : (fun i : Fin (m + k) => g (cast1 i.succ)) =
                            (fun t : Fin (m + k) => g ⟨t.val + 1, by have := t.isLt; omega⟩) := rfl
          rw [hcast_succ, ihm (fun t => g ⟨t.val + 1, by have := t.isLt; omega⟩)]
          rw [sumFp_succ, fpAdd_assoc]
          congr 1
          congr 1
          apply sumFp_congr hpos; intro r
          congr 1; apply Fin.ext; dsimp; omega
      let e : Fin (B + A * B) → Fin ((A + 1) * B) := fun t => ⟨t.val, by have := t.isLt; omega⟩
      let inv : Fin ((A + 1) * B) → Fin (B + A * B) := fun t => ⟨t.val, by have := t.isLt; omega⟩
      rw [← sumFp_bij hpos e inv (fun _ => rfl) (fun _ => rfl)]
      rw [hsplit B (A * B)]
      congr 1
      · apply sumFp_congr hpos; intro j
        simp only [hB, ↓reduceDIte, e, unpackFst, unpackSnd]
        have hd0 : j.val / B = 0 := Nat.div_eq_of_lt j.isLt
        have hm0 : j.val % B = j.val := Nat.mod_eq_of_lt j.isLt
        have h1 : (⟨j.val / B, (Nat.div_lt_iff_lt_mul hB).mpr (by have := j.isLt; omega)⟩ : Fin (A + 1)) = ⟨0, Nat.succ_pos A⟩ :=
          Fin.ext hd0
        have h2 : (⟨j.val % B, Nat.mod_lt j.val hB⟩ : Fin B) = j := Fin.ext hm0
        rw [h1, h2]
      · rw [ih (fun i => f i.succ)]
        apply sumFp_congr hpos; intro r
        simp only [hB, ↓reduceDIte, e, unpackFst, unpackSnd]
        have hd : (B + r.val) / B = r.val / B + 1 := by
          rw [Nat.add_comm, Nat.add_div_right _ hB]
        have hm : (B + r.val) % B = r.val % B := by
          rw [Nat.add_comm, Nat.add_mod_right]
        have h1 : (⟨(B + r.val) / B, (Nat.div_lt_iff_lt_mul hB).mpr (by have := r.isLt; omega)⟩ : Fin (A + 1)) =
                  (⟨r.val / B, (Nat.div_lt_iff_lt_mul hB).mpr r.isLt⟩ : Fin A).succ :=
          Fin.ext hd
        have h2 : (⟨(B + r.val) % B, Nat.mod_lt (B + r.val) hB⟩ : Fin B) = ⟨r.val % B, Nat.mod_lt r.val hB⟩ :=
          Fin.ext hm
        rw [h1, h2]
  · have hB0 : B = 0 := by omega
    subst hB0
    simp only [Nat.mul_zero]
    rw [show sumFp hpos 0 _ = fpZero p hpos from rfl]
    rw [sumFp_congr hpos (fun _ => show sumFp hpos 0 _ = fpZero p hpos from rfl), sumFp_zero]

/-- **UNIFIED WEIGHTED-COUPLING ASYMMETRIC SLICE-RANK MASTER THEOREM**:
    Let `p` be any prime, `c : Fin p`, `d₁ + d₂ + d₃ + 2 ≥ (p - 1) * n`, and let
    `pts : Fin N → (Fin n → Fin p)` be any `N` points in `𝔽_p^n`.
    Suppose a coupling predicate `Φ : Fin N → Fin N → Fin N → Bool` satisfies:
    1. `Φ x x x = true` on the diagonal;
    2. `Φ x y z = true ∧ (pts x + c * pts y + pts z = 0) → x = y ∧ y = z` off-diagonal;
    3. `Φ` factors along each of the 3 coordinates through finite index types `Fin K₁, Fin K₂, Fin K₃`:
       `Φ x y z = P₁ (φ₁ x) y z = P₂ (φ₂ y) x z = P₃ (φ₃ z) x y`.
    THEN:
      `N ≤ K₁ * M_p p n d₁ + K₂ * M_p p n d₂ + K₃ * M_p p n d₃`! -/
theorem weighted_srank_master {p : Nat} (hp : IsPrime p) (c : Fin p)
    (n d₁ d₂ d₃ : Nat) (hdeg : (p - 1) * n ≤ d₁ + d₂ + d₃ + 2)
    (N : Nat) (pts : Fin N → (Fin n → Fin p))
    (Φ : Fin N → Fin N → Fin N → Bool)
    (hΦ_diag : ∀ x : Fin N, Φ x x x = true)
    (hc_diag : ∀ x : Fin N, ∀ t : Fin n,
      (fpAdd (pts x t) (fpAdd (fpMul c (pts x t)) (pts x t))).val = 0)
    (hoff : ∀ x y z : Fin N, Φ x y z = true →
      (∀ t : Fin n, (fpAdd (pts x t) (fpAdd (fpMul c (pts y t)) (pts z t))).val = 0) →
      x = y ∧ y = z)
    (K₁ K₂ K₃ : Nat)
    (φ₁ : Fin N → Fin K₁) (P₁ : Fin K₁ → Fin N → Fin N → Bool)
    (hP₁ : ∀ x y z, Φ x y z = P₁ (φ₁ x) y z)
    (φ₂ : Fin N → Fin K₂) (P₂ : Fin K₂ → Fin N → Fin N → Bool)
    (hP₂ : ∀ x y z, Φ x y z = P₂ (φ₂ y) x z)
    (φ₃ : Fin N → Fin K₃) (P₃ : Fin K₃ → Fin N → Fin N → Bool)
    (hP₃ : ∀ x y z, Φ x y z = P₃ (φ₃ z) x y) :
    N ≤ K₁ * M_p p n d₁ + K₂ * M_p p n d₂ + K₃ * M_p p n d₃ := by
  have hpos := isPrime_pos hp
  have h1 : 1 < p := by have := hp.1; omega
  rcases indicator_asymmetric_slice_decomp hp c n d₁ d₂ d₃ hdeg with
    ⟨f₁, g₁, f₂, g₂, f₃, g₃, hdec⟩
  let indΦ : Fin N → Fin N → Fin N → Fin p := fun x y z =>
    if Φ x y z then fpOne p h1 else fpZero p hpos
  let T : Fin N → Fin N → Fin N → Fin p := fun x y z =>
    fpMul (if (∀ t : Fin n, (fpAdd (pts x t) (fpAdd (fpMul c (pts y t)) (pts z t))).val = 0)
           then fpOne p h1 else fpZero p hpos)
          (indΦ x y z)
  have hT_diag : ∀ x : Fin N, (T x x x).val ≠ 0 := by
    intro x
    dsimp only [T, indΦ]
    rw [ite_eq_left_iff.mpr (fun hn => absurd (hc_diag x) hn), hΦ_diag x]
    rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), fpMul_one h1]
    simp [fpOne]
  have hT_off : ∀ x y z : Fin N, (T x y z).val ≠ 0 → x = y ∧ y = z := by
    intro x y z hnz
    dsimp only [T, indΦ] at hnz
    by_cases hlin : ∀ t : Fin n, (fpAdd (pts x t) (fpAdd (fpMul c (pts y t)) (pts z t))).val = 0
    · by_cases hφ : Φ x y z = true
      · exact hoff x y z hφ hlin
      · exfalso
        have hfalse : Φ x y z = false := Bool.eq_false_iff.mpr hφ
        rw [hfalse] at hnz
        simp only [Bool.false_eq_true, ↓reduceIte, fpMul_zero] at hnz
        exact hnz rfl
    · exfalso
      rw [ite_eq_right_iff.mpr (fun hy => absurd hy hlin), fpZero_mul] at hnz
      exact hnz rfl
  -- Build the expanded slices on `K₁ * M₁`, `K₂ * M₂`, `K₃ * M₃`!
  let M₁ := M_p p n d₁
  let M₂ := M_p p n d₂
  let M₃ := M_p p n d₃
  let F₁ : Fin (K₁ * M₁) → Fin N → Fin p := fun idx x =>
    if hM : 0 < M₁ then
      let k := unpackFst hM idx
      let i := unpackSnd hM idx
      if φ₁ x = k then f₁ i (pts x) else fpZero p hpos
    else fpZero p hpos
  let G₁ : Fin (K₁ * M₁) → Fin N → Fin N → Fin p := fun idx y z =>
    if hM : 0 < M₁ then
      let k := unpackFst hM idx
      let i := unpackSnd hM idx
      if P₁ k y z then g₁ i (pts y) (pts z) else fpZero p hpos
    else fpZero p hpos
  let F₂ : Fin (K₂ * M₂) → Fin N → Fin p := fun idx y =>
    if hM : 0 < M₂ then
      let k := unpackFst hM idx
      let j := unpackSnd hM idx
      if φ₂ y = k then f₂ j (pts y) else fpZero p hpos
    else fpZero p hpos
  let G₂ : Fin (K₂ * M₂) → Fin N → Fin N → Fin p := fun idx x z =>
    if hM : 0 < M₂ then
      let k := unpackFst hM idx
      let j := unpackSnd hM idx
      if P₂ k x z then g₂ j (pts x) (pts z) else fpZero p hpos
    else fpZero p hpos
  let F₃ : Fin (K₃ * M₃) → Fin N → Fin p := fun idx z =>
    if hM : 0 < M₃ then
      let k := unpackFst hM idx
      let l := unpackSnd hM idx
      if φ₃ z = k then f₃ l (pts z) else fpZero p hpos
    else fpZero p hpos
  let G₃ : Fin (K₃ * M₃) → Fin N → Fin N → Fin p := fun idx x y =>
    if hM : 0 < M₃ then
      let k := unpackFst hM idx
      let l := unpackSnd hM idx
      if P₃ k x y then g₃ l (pts x) (pts y) else fpZero p hpos
    else fpZero p hpos
  -- Helper: Kronecker-sum collapse for a single bucket!
  have hbucket : ∀ (K M : Nat) (φv : Fin K) (P : Fin K → Bool)
      (f : Fin M → Fin p) (g : Fin M → Fin p),
      fpMul (sumFp hpos M (fun i => fpMul (f i) (g i)))
            (if P φv then fpOne p h1 else fpZero p hpos) =
      sumFp hpos (K * M) (fun idx =>
        fpMul (if hM : 0 < M then if φv = unpackFst hM idx then f (unpackSnd hM idx) else fpZero p hpos else fpZero p hpos)
              (if hM : 0 < M then if P (unpackFst hM idx) then g (unpackSnd hM idx) else fpZero p hpos else fpZero p hpos)) := by
    intro K M φv P f g
    have hprod := sumFp_prod_eq hpos K M (fun k i =>
      fpMul (if φv = k then f i else fpZero p hpos) (if P k then g i else fpZero p hpos))
    have hrhs_eq : sumFp hpos (K * M) (fun idx =>
        fpMul (if hM : 0 < M then if φv = unpackFst hM idx then f (unpackSnd hM idx) else fpZero p hpos else fpZero p hpos)
              (if hM : 0 < M then if P (unpackFst hM idx) then g (unpackSnd hM idx) else fpZero p hpos else fpZero p hpos)) =
      sumFp hpos (K * M) (fun idx =>
        if hM : 0 < M then
          fpMul (if φv = unpackFst hM idx then f (unpackSnd hM idx) else fpZero p hpos)
                (if P (unpackFst hM idx) then g (unpackSnd hM idx) else fpZero p hpos)
        else fpZero p hpos) := by
      apply sumFp_congr hpos; intro idx
      by_cases hM : 0 < M
      · simp [hM]
      · simp [hM, fpZero_mul]
    rw [hrhs_eq, ← hprod]
    have hinner : ∀ k : Fin K,
        sumFp hpos M (fun i => fpMul (if φv = k then f i else fpZero p hpos) (if P k then g i else fpZero p hpos)) =
        if k = φv then fpMul (sumFp hpos M (fun i => fpMul (f i) (g i))) (if P φv then fpOne p h1 else fpZero p hpos)
        else fpZero p hpos := by
      intro k
      by_cases hk : k = φv
      · subst hk
        simp only [↓reduceIte]
        cases hPk : P k
        · simp only [Bool.false_eq_true, ↓reduceIte, fpMul_zero]
          rw [sumFp_zero]
        · simp only [↓reduceIte, fpMul_one]
      · have hne : φv ≠ k := fun h => hk h.symm
        simp only [hk, hne, ↓reduceIte, fpZero_mul]
        rw [sumFp_zero]
    rw [sumFp_congr hpos hinner, sumFp_kronecker]
  have hT_decomp : ∀ x y z : Fin N,
      T x y z =
        fpAdd (sumFp hpos (K₁ * M₁) (fun a => fpMul (F₁ a x) (G₁ a y z)))
              (fpAdd (sumFp hpos (K₂ * M₂) (fun b => fpMul (F₂ b y) (G₂ b x z)))
                     (sumFp hpos (K₃ * M₃) (fun l => fpMul (F₃ l z) (G₃ l x y)))) := by
    intro x y z
    dsimp only [T, indΦ]
    rw [hdec (pts x) (pts y) (pts z), fpAdd_mul, fpAdd_mul]
    have hb1 := hbucket K₁ M₁ (φ₁ x) (fun k => P₁ k y z) (fun i => f₁ i (pts x)) (fun i => g₁ i (pts y) (pts z))
    have hb2 := hbucket K₂ M₂ (φ₂ y) (fun k => P₂ k x z) (fun j => f₂ j (pts y)) (fun j => g₂ j (pts x) (pts z))
    have hb3 := hbucket K₃ M₃ (φ₃ z) (fun k => P₃ k x y) (fun l => f₃ l (pts z)) (fun l => g₃ l (pts x) (pts y))
    rw [← hP₁ x y z] at hb1
    rw [← hP₂ x y z] at hb2
    rw [← hP₃ x y z] at hb3
    rw [hb1, hb2, hb3]
  exact diag_srank_ge_card hp N (K₁ * M₁) (K₂ * M₂) (K₃ * M₃) T hT_diag hT_off F₁ G₁ F₂ G₂ F₃ G₃ hT_decomp

/-! ### 2. Exact Group Definitions: `(ℤ/6ℤ)^n`, `𝔽₂^m × 𝔽₃^n`, `(ℤ/(6t)ℤ)^n`, Non-Abelian `G × 𝔽₃^n`, `(ℤ/(2p)ℤ)^n` -/

/-- Element of `(ℤ/mℤ)^n` represented as `Fin n → Fin m`. -/
abbrev ZModVec (m n : Nat) := Fin n → Fin m

/-- Constructive `DecidableEq` for finite vectors `Fin n → α` (zero `Classical.choice`!). -/
instance instDecidableEqFinFun {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g =>
    if h : ∀ i : Fin n, f i = g i then isTrue (funext h)
    else isFalse (fun heq => h (fun i => congrFun heq i))

/-- Coordinatewise addition in `(ℤ/mℤ)^n` (`0 < m`). -/
def zmodAdd {m n : Nat} (hm : 0 < m) (x y : ZModVec m n) : ZModVec m n :=
  fun t => ⟨((x t).val + (y t).val) % m, Nat.mod_lt _ hm⟩

/-- Coordinatewise scalar multiplication `k • d` in `(ℤ/mℤ)^n`. -/
def zmodScale {m n : Nat} (hm : 0 < m) (k : Nat) (d : ZModVec m n) : ZModVec m n :=
  fun t => ⟨(k * (d t).val) % m, Nat.mod_lt _ hm⟩

/-- A `k`-term arithmetic progression `(x, x + d, ..., x + (k-1)d)` in `(ℤ/mℤ)^n` is **proper**
    if its `k` terms are pairwise distinct! -/
def IsProperKAP {m n : Nat} (hm : 0 < m) (k : Nat) (A : ZModVec m n → Bool) : Prop :=
  ∃ x d : ZModVec m n,
    (∀ i : Fin k, A (zmodAdd hm x (zmodScale hm i.val d)) = true) ∧
    (∀ i j : Fin k, i ≠ j → zmodAdd hm x (zmodScale hm i.val d) ≠ zmodAdd hm x (zmodScale hm j.val d))

/-- `A ⊆ (ℤ/mℤ)^n` is proper `k`-AP-free iff it contains no proper `k`-AP. -/
def IsProperKAPFree {m n : Nat} (hm : 0 < m) (k : Nat) (A : ZModVec m n → Bool) : Prop :=
  ¬ IsProperKAP hm k A

/-- Exact cardinality of `A ⊆ (ℤ/mℤ)^n`. -/
def cardZMod (m n : Nat) (A : ZModVec m n → Bool) : Nat :=
  ((allExps m n).filter A).length

/-- Exact CRT bijection `(ℤ/6ℤ)^n ↔ 𝔽₂^n × 𝔽₃^n` (`Fin (2^n) × (Fin n → Fin 3)`). -/
def bitsToFin : (n : Nat) → (Fin n → Fin 2) → Fin (2 ^ n)
  | 0,     _ => ⟨0, Nat.two_pow_pos 0⟩
  | n + 1, b =>
      let tail := bitsToFin n (fun i => b i.succ)
      ⟨(b ⟨0, Nat.succ_pos n⟩).val * 2 ^ n + tail.val, by
        have hb := (b ⟨0, Nat.succ_pos n⟩).isLt
        have ht := tail.isLt
        have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
        cases hbv : (b ⟨0, Nat.succ_pos n⟩).val with
        | zero => simp; omega
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; simp; omega⟩

def finToBits : (n : Nat) → Fin (2 ^ n) → (Fin n → Fin 2)
  | 0,     _ => Fin.elim0
  | n + 1, r =>
      let b0 : Fin 2 := ⟨r.val / 2 ^ n, by
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have hlt : r.val < 2 ^ n * 2 := Nat.lt_of_lt_of_eq r.isLt (Nat.pow_succ 2 n)
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; exact hlt)⟩
      let rest := finToBits n ⟨r.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
      vecCons b0 rest

theorem finToBits_bitsToFin : ∀ (n : Nat) (b : Fin n → Fin 2),
    finToBits n (bitsToFin n b) = b := by
  intro n
  induction n with
  | zero => intro b; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro b
    funext i
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    let tail := bitsToFin n (fun j => b j.succ)
    have hdiv : (bitsToFin (n + 1) b).val / 2 ^ n = (b ⟨0, Nat.succ_pos n⟩).val := by
      show ((b ⟨0, Nat.succ_pos n⟩).val * 2 ^ n + tail.val) / 2 ^ n = _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt tail.isLt, Nat.zero_add]
    have hmod : (bitsToFin (n + 1) b).val % 2 ^ n = tail.val := by
      show ((b ⟨0, Nat.succ_pos n⟩).val * 2 ^ n + tail.val) % 2 ^ n = _
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt tail.isLt]
    cases i using Fin.cases with
    | zero =>
      apply Fin.ext
      exact hdiv
    | succ j =>
      change (finToBits n ⟨(bitsToFin (n + 1) b).val % 2 ^ n, Nat.mod_lt _ hpos⟩) j = b j.succ
      have hfin : (⟨(bitsToFin (n + 1) b).val % 2 ^ n, Nat.mod_lt _ hpos⟩ : Fin (2 ^ n)) = tail :=
        Fin.ext hmod
      rw [hfin]
      exact congrFun (ih (fun k => b k.succ)) j

theorem bitsToFin_finToBits : ∀ (n : Nat) (r : Fin (2 ^ n)),
    bitsToFin n (finToBits n r) = r := by
  intro n
  induction n with
  | zero => intro r; apply Fin.ext; have := r.isLt; omega
  | succ n ih =>
    intro r
    apply Fin.ext
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have htail : bitsToFin n (fun i => finToBits (n + 1) r i.succ) =
                 ⟨r.val % 2 ^ n, Nat.mod_lt _ hpos⟩ := ih ⟨r.val % 2 ^ n, Nat.mod_lt _ hpos⟩
    show (r.val / 2 ^ n) * 2 ^ n + (bitsToFin n (fun i => finToBits (n + 1) r i.succ)).val = r.val
    rw [htail]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod r.val (2 ^ n)

/-- CRT map `ℤ/6ℤ ↔ 𝔽₂ × 𝔽₃` coordinatewise (`x ↦ (x mod 2, x mod 3)` and inverse `(b, a) ↦ (3*b + 4*a) mod 6`). -/
def crt6To (n : Nat) (x : ZModVec 6 n) : Fin (2 ^ n) × (Fin n → Fin 3) :=
  (bitsToFin n (fun t => ⟨(x t).val % 2, Nat.mod_lt _ (by decide)⟩),
   fun t => ⟨(x t).val % 3, Nat.mod_lt _ (by decide)⟩)

def crt6From (n : Nat) (ra : Fin (2 ^ n) × (Fin n → Fin 3)) : ZModVec 6 n :=
  let b := finToBits n ra.1
  fun t => ⟨(3 * (b t).val + 4 * (ra.2 t).val) % 6, Nat.mod_lt _ (by decide)⟩

theorem crt6_left_inv (n : Nat) (x : ZModVec 6 n) : crt6From n (crt6To n x) = x := by
  funext t
  apply Fin.ext
  show (3 * (finToBits n (bitsToFin n (fun s => ⟨(x s).val % 2, Nat.mod_lt _ (by decide)⟩)) t).val + 4 * ((x t).val % 3)) % 6 = (x t).val
  rw [finToBits_bitsToFin]
  have hx := (x t).isLt
  dsimp only
  omega

theorem crt6_right_inv (n : Nat) (ra : Fin (2 ^ n) × (Fin n → Fin 3)) :
    crt6To n (crt6From n ra) = ra := by
  rcases ra with ⟨r, a⟩
  unfold crt6To crt6From
  have h1 : (fun t : Fin n => (⟨((3 * (finToBits n r t).val + 4 * (a t).val) % 6) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) =
            finToBits n r := by
    funext t; apply Fin.ext
    have hb := (finToBits n r t).isLt
    have ha := (a t).isLt
    show ((3 * (finToBits n r t).val + 4 * (a t).val) % 6) % 2 = (finToBits n r t).val
    omega
  have h2 : (fun t : Fin n => (⟨((3 * (finToBits n r t).val + 4 * (a t).val) % 6) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) =
            a := by
    funext t; apply Fin.ext
    have hb := (finToBits n r t).isLt
    have ha := (a t).isLt
    show ((3 * (finToBits n r t).val + 4 * (a t).val) % 6) % 3 = (a t).val
    omega
  rw [h1, h2, bitsToFin_finToBits]

/-- Exact CRT cardinality preservation: `|A| in (ℤ/6ℤ)^n = |A ∘ crt6From| in Fin (2^n) × 𝔽₃^n`! -/
theorem card_z6_eq_card_product (n : Nat) (A : ZModVec 6 n → Bool) :
    cardZMod 6 n A = (listA (2 ^ n) 3 n (fun r a => A (crt6From n (r, a)))).length := by
  -- Both lists are Nodup and in explicit bijection via `crt6To` / `crt6From`!
  have hall_nodup : ∀ m k : Nat, (allExps m k).Nodup := by
    intro m k
    induction k with
    | zero => simp [allExps]
    | succ k ih =>
      -- `flatMap` of pairwise-disjoint Nodup lists is Nodup!
      have hfm : ∀ (l : List (Fin m)), l.Nodup →
          (l.flatMap (fun d => (allExps m k).map (vecCons d))).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons d tl ihtl =>
          intro hnd
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ihtl (List.nodup_cons.mp hnd).2, ?_⟩
          · -- `(allExps m k).map (vecCons d)` is Nodup!
            have hmap : ∀ l' : List (Fin k → Fin m), l'.Nodup → (l'.map (vecCons d)).Nodup := by
              intro l'
              induction l' with
              | nil => intro _; exact List.nodup_nil
              | cons u tu ihu =>
                intro hnd'
                rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ihu (List.nodup_cons.mp hnd').2⟩
                rcases List.mem_map.mp hm with ⟨v, hv, hvu⟩
                have huv : v = u := funext (fun i => congrFun hvu i.succ)
                exact (List.nodup_cons.mp hnd').1 (huv ▸ hv)
            exact hmap (allExps m k) ih
          · intro x hx y hy hxy
            subst hxy
            rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
            rcases List.mem_flatMap.mp hy with ⟨d', hd', hy'⟩
            rcases List.mem_map.mp hy' with ⟨v, _, hvu⟩
            have hdd : d' = d := congrFun hvu ⟨0, Nat.succ_pos k⟩
            exact (List.nodup_cons.mp hnd).1 (hdd ▸ hd')
      exact hfm (List.finRange m) (List.nodup_finRange m)
  have hnd1 : ((allExps 6 n).filter A).Nodup := (hall_nodup 6 n).filter _
  have hnd2 : (listA (2 ^ n) 3 n (fun r a => A (crt6From n (r, a)))).Nodup := by
    unfold listA allDomain
    apply List.Pairwise.filter
    have hfm : ∀ (l : List (Fin n → Fin 3)), l.Nodup →
        (l.flatMap (fun a => (List.finRange (2 ^ n)).map (fun r => (r, a)))).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a tl ihtl =>
        intro hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihtl (List.nodup_cons.mp hnd).2, ?_⟩
        · have hmap : ∀ l' : List (Fin (2 ^ n)), l'.Nodup → (l'.map (fun r => (r, a))).Nodup := by
            intro l'; induction l' with
            | nil => intro _; exact List.nodup_nil
            | cons r tr ihr =>
              intro hnd'
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ihr (List.nodup_cons.mp hnd').2⟩
              rcases List.mem_map.mp hm with ⟨r', hr', hrr⟩
              have heq : r' = r := congrArg Prod.fst hrr
              exact (List.nodup_cons.mp hnd').1 (heq ▸ hr')
          exact hmap (List.finRange (2 ^ n)) (List.nodup_finRange (2 ^ n))
        · intro x hx y hy hxy
          subst hxy
          rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
          rcases List.mem_flatMap.mp hy with ⟨a', ha', hy'⟩
          rcases List.mem_map.mp hy' with ⟨r', _, hrr⟩
          have haa : a' = a := congrArg Prod.snd hrr
          exact (List.nodup_cons.mp hnd).1 (haa ▸ ha')
    exact hfm (allExps 3 n) (hall_nodup 3 n)
  -- Bijection between two Nodup lists implies equal lengths!
  have hbij_len : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (l₁ : List α) (l₂ : List β) (f : α → β) (g : β → α),
      l₁.Nodup → l₂.Nodup →
      (∀ x, x ∈ l₁ → f x ∈ l₂ ∧ g (f x) = x) →
      (∀ y, y ∈ l₂ → g y ∈ l₁ ∧ f (g y) = y) →
      l₁.length = l₂.length := by
    intro α β _ _ l₁ l₂ f g hnd1 hnd2 hf hg
    have hle : ∀ {γ δ : Type} [DecidableEq δ] (a : List γ) (b : List δ) (φ : γ → δ),
        a.Nodup → (∀ x y, x ∈ a → y ∈ a → φ x = φ y → x = y) → (∀ x, x ∈ a → φ x ∈ b) →
        a.length ≤ b.length := by
      intro γ δ _ a
      induction a with
      | nil => intros; exact Nat.zero_le _
      | cons u tu ihu =>
        intro b φ hnd hinj hmem
        have hu : φ u ∈ b := hmem u (List.mem_cons_self ..)
        have hut : u ∉ tu := (List.nodup_cons.mp hnd).1
        have ht : tu.Nodup := (List.nodup_cons.mp hnd).2
        have hsub : ∀ x, x ∈ tu → φ x ∈ b.erase (φ u) := fun x hx =>
          (List.mem_erase_of_ne (fun h => hut (hinj x u (List.mem_cons_of_mem _ hx) (List.mem_cons_self ..) h ▸ hx))).mpr
            (hmem x (List.mem_cons_of_mem _ hx))
        have hih := ihu (b.erase (φ u)) φ ht
          (fun x y hx hy h => hinj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) h) hsub
        have her : (b.erase (φ u)).length + 1 = b.length := by
          rw [List.length_erase_of_mem hu]; have := List.length_pos_of_mem hu; omega
        simp only [List.length_cons]; omega
    have h1 := hle l₁ l₂ f hnd1
      (fun x y hx hy h => by rw [← (hf x hx).2, ← (hf y hy).2, h])
      (fun x hx => (hf x hx).1)
    have h2 := hle l₂ l₁ g hnd2
      (fun x y hx hy h => by rw [← (hg x hx).2, ← (hg y hy).2, h])
      (fun x hx => (hg x hx).1)
    omega
  exact hbij_len ((allExps 6 n).filter A) (listA (2 ^ n) 3 n (fun r a => A (crt6From n (r, a))))
    (crt6To n) (crt6From n) hnd1 hnd2
    (fun x hx => by
      have hAx : A x = true := (List.mem_filter.mp hx).2
      refine ⟨?_, crt6_left_inv n x⟩
      simp only [listA, allDomain, List.mem_filter, List.mem_flatMap, List.mem_map]
      refine ⟨⟨(crt6To n x).2, allExps_mem _, (crt6To n x).1, List.mem_finRange _, rfl⟩, ?_⟩
      change A (crt6From n (crt6To n x)) = true
      rw [crt6_left_inv n x]; exact hAx)
    (fun ra hra => by
      simp only [listA, allDomain, List.mem_filter, List.mem_flatMap, List.mem_map] at hra
      exact ⟨List.mem_filter.mpr ⟨allExps_mem _, hra.2⟩, crt6_right_inv n ra⟩)

/-! ### 3. Unbalanced Product `Fin M × 𝔽₃^n` Proper 4/5/6-AP Avoidance & Master Asymmetric Bounds -/

/-- Generic 4-AP avoidance on `Fin M × 𝔽₃^n` (holds for `𝔽₂^m × 𝔽₃^n`, `(ℤ/6ℤ)^n`,
    and ANY finite group `G × 𝔽₃^n` where distinct elements of each block have order-2 ratio!).
    Explicitly: no `r ≠ s` in the same block `L` and pairwise-distinct `a₁, a₂, a₃ ∈ 𝔽₃^n`
    with `a₁ + a₂ + a₃ = 0` such that `(r, a₁), (s, a₂), (r, a₃), (s, a₁) ∈ A`. -/
def Block4APFree (M L n : Nat) (A : Fin M → (Fin n → Fin 3) → Bool) : Prop :=
  ∀ (r s : Fin M) (a₁ a₂ a₃ : Fin n → Fin 3),
    r ≠ s → s.val / L = r.val / L →
    (∀ t : Fin n, (fpAdd (a₁ t) (fpAdd (a₂ t) (a₃ t))).val = 0) →
    A r a₁ = true → A s a₂ = true → A r a₃ = true → A s a₁ = true →
    a₁ = a₂ ∧ a₂ = a₃

/-- Generic 5-AP avoidance on `Fin M × 𝔽₃^n`:
    additionally requires `(r, a₂) ∈ A`. -/
def Block5APFree (M L n : Nat) (A : Fin M → (Fin n → Fin 3) → Bool) : Prop :=
  ∀ (r s : Fin M) (a₁ a₂ a₃ : Fin n → Fin 3),
    r ≠ s → s.val / L = r.val / L →
    (∀ t : Fin n, (fpAdd (a₁ t) (fpAdd (a₂ t) (a₃ t))).val = 0) →
    A r a₁ = true → A s a₂ = true → A r a₃ = true → A s a₁ = true → A r a₂ = true →
    a₁ = a₂ ∧ a₂ = a₃

/-- Generic 6-AP avoidance on `Fin M × 𝔽₃^n`:
    additionally requires `(r, a₂) ∈ A` and `(s, a₃) ∈ A`. -/
def Block6APFree (M L n : Nat) (A : Fin M → (Fin n → Fin 3) → Bool) : Prop :=
  ∀ (r s : Fin M) (a₁ a₂ a₃ : Fin n → Fin 3),
    r ≠ s → s.val / L = r.val / L →
    (∀ t : Fin n, (fpAdd (a₁ t) (fpAdd (a₂ t) (a₃ t))).val = 0) →
    A r a₁ = true → A s a₂ = true → A r a₃ = true → A s a₁ = true → A r a₂ = true → A s a₃ = true →
    a₁ = a₂ ∧ a₂ = a₃

/-- Helper in `𝔽₃^n`: if `a₁ + a₂ + a₃ = 0`, then `a₁ = a₂ ↔ a₂ = a₃ ↔ a₁ = a₃`! -/
theorem f3_sum_zero_eq_dichotomy {n : Nat} {a₁ a₂ a₃ : Fin n → Fin 3}
    (hsum : ∀ t : Fin n, (fpAdd (a₁ t) (fpAdd (a₂ t) (a₃ t))).val = 0) :
    (a₁ = a₂ → a₂ = a₃) ∧ (a₂ = a₃ → a₁ = a₂) ∧ (a₁ = a₃ → a₁ = a₂) := by
  have hcoord : ∀ t : Fin n, ((a₁ t).val + (a₂ t).val + (a₃ t).val) % 3 = 0 := by
    intro t
    have ht := hsum t
    dsimp only [fpAdd] at ht
    rw [Nat.add_mod_mod, ← Nat.add_assoc] at ht
    exact ht
  refine ⟨fun h12 => ?_, fun h23 => ?_, fun h13 => ?_⟩
  · funext t; apply Fin.ext
    have h1 := congrArg Fin.val (congrFun h12 t)
    have ht := hcoord t
    have ha1 := (a₁ t).isLt; have ha2 := (a₂ t).isLt; have ha3 := (a₃ t).isLt
    omega
  · funext t; apply Fin.ext
    have h2 := congrArg Fin.val (congrFun h23 t)
    have ht := hcoord t
    have ha1 := (a₁ t).isLt; have ha2 := (a₂ t).isLt; have ha3 := (a₃ t).isLt
    omega
  · funext t; apply Fin.ext
    have h3 := congrArg Fin.val (congrFun h13 t)
    have ht := hcoord t
    have ha1 := (a₁ t).isLt; have ha2 := (a₂ t).isLt; have ha3 := (a₃ t).isLt
    omega

/-- Key CRT bridge: in `(ℤ/6ℤ)^n`, given `r ≠ s` and `a₁ + a₂ + a₃ = 0` in `𝔽₃^n`, the 6 points
    `(r, a₁), (s, a₂), (r, a₃), (s, a₁), (r, a₂), (s, a₃)` form a genuine arithmetic progression
    `x + j • d` in `(ℤ/6ℤ)^n`, which is proper whenever `¬(a₁ = a₂ ∧ a₂ = a₃)`! -/
theorem crt6_ap_witness (n : Nat) (r s : Fin (2 ^ n)) (a₁ a₂ a₃ : Fin n → Fin 3)
    (hsum : ∀ t : Fin n, (fpAdd (a₁ t) (fpAdd (a₂ t) (a₃ t))).val = 0) :
    ∃ x d : ZModVec 6 n,
      zmodAdd (by decide) x (zmodScale (by decide) 0 d) = crt6From n (r, a₁) ∧
      zmodAdd (by decide) x (zmodScale (by decide) 1 d) = crt6From n (s, a₂) ∧
      zmodAdd (by decide) x (zmodScale (by decide) 2 d) = crt6From n (r, a₃) ∧
      zmodAdd (by decide) x (zmodScale (by decide) 3 d) = crt6From n (s, a₁) ∧
      zmodAdd (by decide) x (zmodScale (by decide) 4 d) = crt6From n (r, a₂) ∧
      zmodAdd (by decide) x (zmodScale (by decide) 5 d) = crt6From n (s, a₃) := by
  let x := crt6From n (r, a₁)
  let x₁ := crt6From n (s, a₂)
  let d : ZModVec 6 n := fun t => ⟨(6 + (x₁ t).val - (x t).val) % 6, Nat.mod_lt _ (by decide)⟩
  refine ⟨x, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext t; apply Fin.ext; dsimp only [zmodAdd, zmodScale, x]; have := (crt6From n (r, a₁) t).isLt; omega
  · funext t; apply Fin.ext; dsimp only [zmodAdd, zmodScale, d, x, x₁]; have := (crt6From n (r, a₁) t).isLt; have := (crt6From n (s, a₂) t).isLt; omega
  · funext t; apply Fin.ext
    have ht := hsum t; dsimp only [fpAdd] at ht
    have hbr := (finToBits n r t).isLt; have hbs := (finToBits n s t).isLt
    have ha1 := (a₁ t).isLt; have ha2 := (a₂ t).isLt; have ha3 := (a₃ t).isLt
    dsimp only [zmodAdd, zmodScale, d, x, x₁, crt6From]
    omega
  · funext t; apply Fin.ext
    have hbr := (finToBits n r t).isLt; have hbs := (finToBits n s t).isLt
    have ha1 := (a₁ t).isLt; have ha2 := (a₂ t).isLt
    dsimp only [zmodAdd, zmodScale, d, x, x₁, crt6From]
    omega
  · funext t; apply Fin.ext
    have hbr := (finToBits n r t).isLt; have hbs := (finToBits n s t).isLt
    have ha1 := (a₁ t).isLt; have ha2 := (a₂ t).isLt
    dsimp only [zmodAdd, zmodScale, d, x, x₁, crt6From]
    omega
  · funext t; apply Fin.ext
    have ht := hsum t; dsimp only [fpAdd] at ht
    have hbr := (finToBits n r t).isLt; have hbs := (finToBits n s t).isLt
    have ha1 := (a₁ t).isLt; have ha2 := (a₂ t).isLt; have ha3 := (a₃ t).isLt
    dsimp only [zmodAdd, zmodScale, d, x, x₁, crt6From]
    omega

/-- Proper 4-AP-freeness in `(ℤ/6ℤ)^n` implies `Block4APFree` for EVERY block size `L`! -/
theorem proper4APFree_z6_to_block (n L : Nat) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 4 A) :
    Block4APFree (2 ^ n) L n (fun r a => A (crt6From n (r, a))) := by
  intro r s a₁ a₂ a₃ hrs _ hsum h0 h1 h2 h3
  by_cases heq : a₁ = a₂ ∧ a₂ = a₃
  · exact heq
  · exfalso
    have hdic := f3_sum_zero_eq_dichotomy hsum
    have h12 : a₁ ≠ a₂ := fun h => heq ⟨h, hdic.1 h⟩
    have h23 : a₂ ≠ a₃ := fun h => heq ⟨hdic.2.1 h, h⟩
    have h13 : a₁ ≠ a₃ := fun h => heq ⟨hdic.2.2 h, hdic.1 (hdic.2.2 h)⟩
    rcases crt6_ap_witness n r s a₁ a₂ a₃ hsum with ⟨x, d, hp0, hp1, hp2, hp3, _, _⟩
    apply hfree
    refine ⟨x, d, fun i => ?_, fun i j hij heq_ij => ?_⟩
    · match i with
      | ⟨0, _⟩ => rw [hp0]; exact h0
      | ⟨1, _⟩ => rw [hp1]; exact h1
      | ⟨2, _⟩ => rw [hp2]; exact h2
      | ⟨3, _⟩ => rw [hp3]; exact h3
    · have hinj : ∀ p q : Fin (2 ^ n) × (Fin n → Fin 3), crt6From n p = crt6From n q → p = q := by
        intro p q h
        have := congrArg (crt6To n) h
        rw [crt6_right_inv, crt6_right_inv] at this; exact this
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact hij rfl
      | ⟨0, _⟩, ⟨1, _⟩ => rw [hp0, hp1] at heq_ij; exact hrs (congrArg Prod.fst (hinj _ _ heq_ij))
      | ⟨0, _⟩, ⟨2, _⟩ => rw [hp0, hp2] at heq_ij; exact h13 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨0, _⟩, ⟨3, _⟩ => rw [hp0, hp3] at heq_ij; exact hrs (congrArg Prod.fst (hinj _ _ heq_ij))
      | ⟨1, _⟩, ⟨0, _⟩ => rw [hp1, hp0] at heq_ij; exact hrs (congrArg Prod.fst (hinj _ _ heq_ij)).symm
      | ⟨1, _⟩, ⟨2, _⟩ => rw [hp1, hp2] at heq_ij; exact hrs (congrArg Prod.fst (hinj _ _ heq_ij)).symm
      | ⟨1, _⟩, ⟨3, _⟩ => rw [hp1, hp3] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨2, _⟩, ⟨0, _⟩ => rw [hp2, hp0] at heq_ij; exact h13 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨2, _⟩, ⟨1, _⟩ => rw [hp2, hp1] at heq_ij; exact hrs (congrArg Prod.fst (hinj _ _ heq_ij))
      | ⟨2, _⟩, ⟨3, _⟩ => rw [hp2, hp3] at heq_ij; exact hrs (congrArg Prod.fst (hinj _ _ heq_ij))
      | ⟨3, _⟩, ⟨0, _⟩ => rw [hp3, hp0] at heq_ij; exact hrs (congrArg Prod.fst (hinj _ _ heq_ij)).symm
      | ⟨3, _⟩, ⟨1, _⟩ => rw [hp3, hp1] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨3, _⟩, ⟨2, _⟩ => rw [hp3, hp2] at heq_ij; exact hrs (congrArg Prod.fst (hinj _ _ heq_ij)).symm

/-- Proper 5-AP-freeness in `(ℤ/6ℤ)^n` implies `Block5APFree` for EVERY block size `L`! -/
theorem proper5APFree_z6_to_block (n L : Nat) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 5 A) :
    Block5APFree (2 ^ n) L n (fun r a => A (crt6From n (r, a))) := by
  intro r s a₁ a₂ a₃ hrs _ hsum h0 h1 h2 h3 h4
  by_cases heq : a₁ = a₂ ∧ a₂ = a₃
  · exact heq
  · exfalso
    have hdic := f3_sum_zero_eq_dichotomy hsum
    have h12 : a₁ ≠ a₂ := fun h => heq ⟨h, hdic.1 h⟩
    have h23 : a₂ ≠ a₃ := fun h => heq ⟨hdic.2.1 h, h⟩
    have h13 : a₁ ≠ a₃ := fun h => heq ⟨hdic.2.2 h, hdic.1 (hdic.2.2 h)⟩
    rcases crt6_ap_witness n r s a₁ a₂ a₃ hsum with ⟨x, d, hp0, hp1, hp2, hp3, hp4, _⟩
    apply hfree
    refine ⟨x, d, fun i => ?_, fun i j hij heq_ij => ?_⟩
    · match i with
      | ⟨0, _⟩ => rw [hp0]; exact h0
      | ⟨1, _⟩ => rw [hp1]; exact h1
      | ⟨2, _⟩ => rw [hp2]; exact h2
      | ⟨3, _⟩ => rw [hp3]; exact h3
      | ⟨4, _⟩ => rw [hp4]; exact h4
    · have hinj : ∀ p q : Fin (2 ^ n) × (Fin n → Fin 3), crt6From n p = crt6From n q → p = q := by
        intro p q h; have := congrArg (crt6To n) h; rw [crt6_right_inv, crt6_right_inv] at this; exact this
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ => exact hij rfl
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨3, _⟩ =>
        try rw [hp0] at heq_ij
        try rw [hp1] at heq_ij
        try rw [hp2] at heq_ij
        try rw [hp3] at heq_ij
        try rw [hp4] at heq_ij
        exact hrs (congrArg Prod.fst (hinj _ _ heq_ij))
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨4, _⟩ =>
        try rw [hp0] at heq_ij
        try rw [hp1] at heq_ij
        try rw [hp2] at heq_ij
        try rw [hp3] at heq_ij
        try rw [hp4] at heq_ij
        exact hrs (congrArg Prod.fst (hinj _ _ heq_ij)).symm
      | ⟨0, _⟩, ⟨2, _⟩ => rw [hp0, hp2] at heq_ij; exact h13 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨2, _⟩, ⟨0, _⟩ => rw [hp2, hp0] at heq_ij; exact h13 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨0, _⟩, ⟨4, _⟩ => rw [hp0, hp4] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨4, _⟩, ⟨0, _⟩ => rw [hp4, hp0] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨2, _⟩, ⟨4, _⟩ => rw [hp2, hp4] at heq_ij; exact h23 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨4, _⟩, ⟨2, _⟩ => rw [hp4, hp2] at heq_ij; exact h23 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨1, _⟩, ⟨3, _⟩ => rw [hp1, hp3] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨3, _⟩, ⟨1, _⟩ => rw [hp3, hp1] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij))

/-- Proper 6-AP-freeness in `(ℤ/6ℤ)^n` implies `Block6APFree` for EVERY block size `L`! -/
theorem proper6APFree_z6_to_block (n L : Nat) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 6 A) :
    Block6APFree (2 ^ n) L n (fun r a => A (crt6From n (r, a))) := by
  intro r s a₁ a₂ a₃ hrs _ hsum h0 h1 h2 h3 h4 h5
  by_cases heq : a₁ = a₂ ∧ a₂ = a₃
  · exact heq
  · exfalso
    have hdic := f3_sum_zero_eq_dichotomy hsum
    have h12 : a₁ ≠ a₂ := fun h => heq ⟨h, hdic.1 h⟩
    have h23 : a₂ ≠ a₃ := fun h => heq ⟨hdic.2.1 h, h⟩
    have h13 : a₁ ≠ a₃ := fun h => heq ⟨hdic.2.2 h, hdic.1 (hdic.2.2 h)⟩
    rcases crt6_ap_witness n r s a₁ a₂ a₃ hsum with ⟨x, d, hp0, hp1, hp2, hp3, hp4, hp5⟩
    apply hfree
    refine ⟨x, d, fun i => ?_, fun i j hij heq_ij => ?_⟩
    · match i with
      | ⟨0, _⟩ => rw [hp0]; exact h0
      | ⟨1, _⟩ => rw [hp1]; exact h1
      | ⟨2, _⟩ => rw [hp2]; exact h2
      | ⟨3, _⟩ => rw [hp3]; exact h3
      | ⟨4, _⟩ => rw [hp4]; exact h4
      | ⟨5, _⟩ => rw [hp5]; exact h5
    · have hinj : ∀ p q : Fin (2 ^ n) × (Fin n → Fin 3), crt6From n p = crt6From n q → p = q := by
        intro p q h; have := congrArg (crt6To n) h; rw [crt6_right_inv, crt6_right_inv] at this; exact this
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ => exact hij rfl
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨5, _⟩
      | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨5, _⟩
      | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨5, _⟩ =>
        try rw [hp0] at heq_ij
        try rw [hp1] at heq_ij
        try rw [hp2] at heq_ij
        try rw [hp3] at heq_ij
        try rw [hp4] at heq_ij
        try rw [hp5] at heq_ij
        exact hrs (congrArg Prod.fst (hinj _ _ heq_ij))
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨0, _⟩
      | ⟨1, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨2, _⟩
      | ⟨1, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨4, _⟩ =>
        try rw [hp0] at heq_ij
        try rw [hp1] at heq_ij
        try rw [hp2] at heq_ij
        try rw [hp3] at heq_ij
        try rw [hp4] at heq_ij
        try rw [hp5] at heq_ij
        exact hrs (congrArg Prod.fst (hinj _ _ heq_ij)).symm
      | ⟨0, _⟩, ⟨2, _⟩ => rw [hp0, hp2] at heq_ij; exact h13 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨2, _⟩, ⟨0, _⟩ => rw [hp2, hp0] at heq_ij; exact h13 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨0, _⟩, ⟨4, _⟩ => rw [hp0, hp4] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨4, _⟩, ⟨0, _⟩ => rw [hp4, hp0] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨2, _⟩, ⟨4, _⟩ => rw [hp2, hp4] at heq_ij; exact h23 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨4, _⟩, ⟨2, _⟩ => rw [hp4, hp2] at heq_ij; exact h23 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨1, _⟩, ⟨3, _⟩ => rw [hp1, hp3] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨3, _⟩, ⟨1, _⟩ => rw [hp3, hp1] at heq_ij; exact h12 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨1, _⟩, ⟨5, _⟩ => rw [hp1, hp5] at heq_ij; exact h23 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨5, _⟩, ⟨1, _⟩ => rw [hp5, hp1] at heq_ij; exact h23 (congrArg Prod.snd (hinj _ _ heq_ij)).symm
      | ⟨3, _⟩, ⟨5, _⟩ => rw [hp3, hp5] at heq_ij; exact h13 (congrArg Prod.snd (hinj _ _ heq_ij))
      | ⟨5, _⟩, ⟨3, _⟩ => rw [hp5, hp3] at heq_ij; exact h13 (congrArg Prod.snd (hinj _ _ heq_ij)).symm

/-! ### 4. THE THREE HEADLINE ASYMMETRIC SLICE-RANK BOUNDS (ALL `M`, `L ≥ 2`, `n`, `d₁, d₂, d₃`) -/

/-- Helper: `listPaired` is `Nodup`! -/
theorem listPaired_nodup (M L p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool) :
    (listPaired M L p n A).Nodup := by
  unfold listPaired listA allDomain
  apply List.Pairwise.filter
  apply List.Pairwise.filter
  have hall_nodup : ∀ k : Nat, (allExps p k).Nodup := by
    intro k
    induction k with
    | zero => simp [allExps]
    | succ k ih =>
      have hfm : ∀ (l : List (Fin p)), l.Nodup →
          (l.flatMap (fun d => (allExps p k).map (vecCons d))).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons d tl ihtl =>
          intro hnd
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ihtl (List.nodup_cons.mp hnd).2, ?_⟩
          · have hmap : ∀ l' : List (Fin k → Fin p), l'.Nodup → (l'.map (vecCons d)).Nodup := by
              intro l'; induction l' with
              | nil => intro _; exact List.nodup_nil
              | cons u tu ihu =>
                intro hnd'
                rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ihu (List.nodup_cons.mp hnd').2⟩
                rcases List.mem_map.mp hm with ⟨v, hv, hvu⟩
                have huv : v = u := funext (fun i => congrFun hvu i.succ)
                exact (List.nodup_cons.mp hnd').1 (huv ▸ hv)
            exact hmap (allExps p k) ih
          · intro x hx y hy hxy
            subst hxy
            rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
            rcases List.mem_flatMap.mp hy with ⟨d', hd', hy'⟩
            rcases List.mem_map.mp hy' with ⟨v, _, hvu⟩
            have hdd : d' = d := congrFun hvu ⟨0, Nat.succ_pos k⟩
            exact (List.nodup_cons.mp hnd).1 (hdd ▸ hd')
      exact hfm (List.finRange p) (List.nodup_finRange p)
  have hfm : ∀ (l : List (Fin n → Fin p)), l.Nodup →
      (l.flatMap (fun a => (List.finRange M).map (fun r => (r, a)))).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a tl ihtl =>
      intro hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ihtl (List.nodup_cons.mp hnd).2, ?_⟩
      · have hmap : ∀ l' : List (Fin M), l'.Nodup → (l'.map (fun r => (r, a))).Nodup := by
          intro l'; induction l' with
          | nil => intro _; exact List.nodup_nil
          | cons r tr ihr =>
            intro hnd'
            rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ihr (List.nodup_cons.mp hnd').2⟩
            rcases List.mem_map.mp hm with ⟨r', hr', hrr⟩
            have heq : r' = r := congrArg Prod.fst hrr
            exact (List.nodup_cons.mp hnd').1 (heq ▸ hr')
        exact hmap (List.finRange M) (List.nodup_finRange M)
      · intro x hx y hy hxy
        subst hxy
        rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨a', ha', hy'⟩
        rcases List.mem_map.mp hy' with ⟨r', _, hrr⟩
        have haa : a' = a := congrArg Prod.snd hrr
        exact (List.nodup_cons.mp hnd).1 (haa ▸ ha')
  exact hfm (allExps p n) (hall_nodup n)

/-- **THEOREM A — MASTER COSET-DERANGEMENT ASYMMETRIC SLICE-RANK BOUND FOR `4-AP`-FREE SETS**
    (1 heavy coordinate `M*(L-1)`, 2 light coordinates `M` and `M`!):
    For EVERY `M`, `L ≥ 2`, `n`, every `d₁ + d₂ + d₃ + 2 ≥ 2 * n`, and every `Block4APFree` set `A`:
      `|A| ≤ numBlocks M L * 3^n + M * (L - 1) * M_p 3 n d₁ + M * M_p 3 n d₂ + M * M_p 3 n d₃`! -/
theorem block4APFree_asymmetric_bound (M L n d₁ d₂ d₃ : Nat) (hL : 2 ≤ L)
    (hdeg : 2 * n ≤ d₁ + d₂ + d₃ + 2)
    (A : Fin M → (Fin n → Fin 3) → Bool)
    (hfree : Block4APFree M L n A) :
    (listA M 3 n A).length ≤
      numBlocks M L * 3 ^ n +
      (M * (L - 1)) * M_p 3 n d₁ + M * M_p 3 n d₂ + M * M_p 3 n d₃ := by
  let lp := listPaired M L 3 n A
  let N := lp.length
  let rOf : Fin N → Fin M := fun x => (lp.get x).1
  let aOf : Fin N → (Fin n → Fin 3) := fun x => (lp.get x).2
  let piOf : Fin N → Fin M := fun x => blockPi M L 3 n A (aOf x) (rOf x)
  have hpaired : ∀ x : Fin N, isPaired M L 3 n A (rOf x) (aOf x) = true :=
    fun x => listPaired_mem_iff.mp (List.get_mem lp x)
  let Φ : Fin N → Fin N → Fin N → Bool := fun x y z =>
    decide (piOf y = piOf x) && decide (rOf z = rOf x)
  have hΦ_diag : ∀ x : Fin N, Φ x x x = true := fun x => by simp [Φ]
  have hc_diag : ∀ x : Fin N, ∀ t : Fin n,
      (fpAdd (aOf x t) (fpAdd (fpMul (fpOne 3 (by decide)) (aOf x t)) (aOf x t))).val = 0 := by
    intro x t
    rw [fpOne_mul (by decide)]
    have hv := (aOf x t).isLt
    show ((aOf x t).val + ((aOf x t).val + (aOf x t).val) % 3) % 3 = 0
    omega
  have hoff : ∀ x y z : Fin N, Φ x y z = true →
      (∀ t : Fin n, (fpAdd (aOf x t) (fpAdd (fpMul (fpOne 3 (by decide)) (aOf y t)) (aOf z t))).val = 0) →
      x = y ∧ y = z := by
    intro x y z hφ hlin
    have hparts := (Bool.and_eq_true _ _).mp hφ
    have hpi_eq : piOf y = piOf x := of_decide_eq_true hparts.1
    have hrz_eq : rOf z = rOf x := of_decide_eq_true hparts.2
    have hsum : ∀ t : Fin n, (fpAdd (aOf x t) (fpAdd (aOf y t) (aOf z t))).val = 0 := by
      intro t; have ht := hlin t; rwa [fpOne_mul (by decide)] at ht
    have hAx : A (rOf x) (aOf x) = true := ((Bool.and_eq_true _ _).mp (hpaired x)).1
    have hAsx : A (piOf x) (aOf x) = true := blockPi_mem_A (hpaired x)
    have hAsy : A (piOf x) (aOf y) = true := by rw [← hpi_eq]; exact blockPi_mem_A (hpaired y)
    have hArz : A (rOf x) (aOf z) = true := by rw [← hrz_eq]; exact ((Bool.and_eq_true _ _).mp (hpaired z)).1
    have hne : rOf x ≠ piOf x := (blockPi_ne_self (hpaired x)).symm
    have hblk : (piOf x).val / L = (rOf x).val / L := blockPi_same_block (hpaired x)
    rcases hfree (rOf x) (piOf x) (aOf x) (aOf y) (aOf z) hne hblk hsum hAx hAsy hArz hAsx with ⟨ha12, ha23⟩
    have hrx_y : rOf y = rOf x := by
      have hpy' : isPaired M L 3 n A (rOf y) (aOf x) = true := ha12 ▸ hpaired y
      have hpi' : blockPi M L 3 n A (aOf x) (rOf y) = blockPi M L 3 n A (aOf x) (rOf x) := by
        simpa only [piOf, ha12] using hpi_eq
      exact blockPi_inj hpy' (hpaired x) hpi'
    have hxy : lp.get x = lp.get y := Prod.ext hrx_y.symm ha12
    have hyz : lp.get y = lp.get z := Prod.ext (hrx_y.trans hrz_eq.symm) ha23
    exact ⟨list_nodup_get_inj (listPaired_nodup M L 3 n A) hxy,
           list_nodup_get_inj (listPaired_nodup M L 3 n A) hyz⟩
  -- Factor `Φ` along all 3 slots with sizes `M * (L - 1)`, `M`, `M`!
  let φ₁ : Fin N → Fin (M * (L - 1)) := fun x => edgeCode hL (rOf x) (piOf x)
  let P₁ : Fin (M * (L - 1)) → Fin N → Fin N → Bool := fun e y z =>
    let rs := decodeEdgeVal L e.val
    decide ((piOf y).val = rs.2) && decide ((rOf z).val = rs.1)
  have hP₁ : ∀ x y z, Φ x y z = P₁ (φ₁ x) y z := by
    intro x y z
    dsimp only [Φ, P₁, φ₁]
    rw [decodeEdgeVal_edgeCode hL (blockPi_same_block (hpaired x)) (blockPi_ne_self (hpaired x))]
    have h1 : decide (piOf y = piOf x) = decide ((piOf y).val = (piOf x).val) := by
      by_cases h : piOf y = piOf x
      · simp [h]
      · have hv : (piOf y).val ≠ (piOf x).val := fun hv => h (Fin.ext hv)
        simp [h, hv]
    have h2 : decide (rOf z = rOf x) = decide ((rOf z).val = (rOf x).val) := by
      by_cases h : rOf z = rOf x
      · simp [h]
      · have hv : (rOf z).val ≠ (rOf x).val := fun hv => h (Fin.ext hv)
        simp [h, hv]
    rw [h1, h2]
  have hpaired_le := weighted_srank_master isPrime_3 (fpOne 3 (by decide)) n d₁ d₂ d₃ hdeg N aOf Φ
    hΦ_diag hc_diag hoff
    (M * (L - 1)) M M
    φ₁ P₁ hP₁
    piOf (fun s x z => decide (s = piOf x) && decide (rOf z = rOf x)) (fun _ _ _ => rfl)
    rOf (fun r x y => decide (piOf y = piOf x) && decide (r = rOf x)) (fun _ _ _ => rfl)
  have hsplit := cardA_eq_unpaired_add_paired M L 3 n A
  have hunp := card_unpaired_le M L 3 n (by omega) A
  have hpl : (listPaired M L 3 n A).length ≤
      (M * (L - 1)) * M_p 3 n d₁ + M * M_p 3 n d₂ + M * M_p 3 n d₃ := hpaired_le
  omega

/-- **THEOREM B — MASTER COSET-DERANGEMENT ASYMMETRIC SLICE-RANK BOUND FOR `5-AP`-FREE SETS**
    (2 heavy coordinates `M*(L-1)`, 1 light coordinate `M`!):
      `|A| ≤ numBlocks M L * 3^n + M * (L - 1) * M_p 3 n d₁ + M * (L - 1) * M_p 3 n d₂ + M * M_p 3 n d₃`! -/
theorem block5APFree_asymmetric_bound (M L n d₁ d₂ d₃ : Nat) (hL : 2 ≤ L)
    (hdeg : 2 * n ≤ d₁ + d₂ + d₃ + 2)
    (A : Fin M → (Fin n → Fin 3) → Bool)
    (hfree : Block5APFree M L n A) :
    (listA M 3 n A).length ≤
      numBlocks M L * 3 ^ n +
      (M * (L - 1)) * M_p 3 n d₁ + (M * (L - 1)) * M_p 3 n d₂ + M * M_p 3 n d₃ := by
  let lp := listPaired M L 3 n A
  let N := lp.length
  let rOf : Fin N → Fin M := fun x => (lp.get x).1
  let aOf : Fin N → (Fin n → Fin 3) := fun x => (lp.get x).2
  let piOf : Fin N → Fin M := fun x => blockPi M L 3 n A (aOf x) (rOf x)
  have hpaired : ∀ x : Fin N, isPaired M L 3 n A (rOf x) (aOf x) = true :=
    fun x => listPaired_mem_iff.mp (List.get_mem lp x)
  let edgeOf : Fin N → Fin (M * (L - 1)) := fun x => edgeCode hL (rOf x) (piOf x)
  let Φ : Fin N → Fin N → Fin N → Bool := fun x y z =>
    decide (edgeOf y = edgeOf x) && decide (rOf z = rOf x)
  have hΦ_diag : ∀ x : Fin N, Φ x x x = true := fun x => by simp [Φ]
  have hc_diag : ∀ x : Fin N, ∀ t : Fin n,
      (fpAdd (aOf x t) (fpAdd (fpMul (fpOne 3 (by decide)) (aOf x t)) (aOf x t))).val = 0 := by
    intro x t; rw [fpOne_mul (by decide)]; have := (aOf x t).isLt
    show ((aOf x t).val + ((aOf x t).val + (aOf x t).val) % 3) % 3 = 0; omega
  have hoff : ∀ x y z : Fin N, Φ x y z = true →
      (∀ t : Fin n, (fpAdd (aOf x t) (fpAdd (fpMul (fpOne 3 (by decide)) (aOf y t)) (aOf z t))).val = 0) →
      x = y ∧ y = z := by
    intro x y z hφ hlin
    have hparts := (Bool.and_eq_true _ _).mp hφ
    have hedge_eq : edgeOf y = edgeOf x := of_decide_eq_true hparts.1
    have hrz_eq : rOf z = rOf x := of_decide_eq_true hparts.2
    have hpair_eq := (edgeCode_eq_iff hL
      (blockPi_same_block (hpaired y)) (blockPi_ne_self (hpaired y))
      (blockPi_same_block (hpaired x)) (blockPi_ne_self (hpaired x))).mp hedge_eq
    have hry_eq : rOf y = rOf x := hpair_eq.1
    have hpi_eq : piOf y = piOf x := hpair_eq.2
    have hsum : ∀ t : Fin n, (fpAdd (aOf x t) (fpAdd (aOf y t) (aOf z t))).val = 0 := by
      intro t; have ht := hlin t; rwa [fpOne_mul (by decide)] at ht
    have hAx : A (rOf x) (aOf x) = true := ((Bool.and_eq_true _ _).mp (hpaired x)).1
    have hAsx : A (piOf x) (aOf x) = true := blockPi_mem_A (hpaired x)
    have hAsy : A (piOf x) (aOf y) = true := by rw [← hpi_eq]; exact blockPi_mem_A (hpaired y)
    have hAry : A (rOf x) (aOf y) = true := by rw [← hry_eq]; exact ((Bool.and_eq_true _ _).mp (hpaired y)).1
    have hArz : A (rOf x) (aOf z) = true := by rw [← hrz_eq]; exact ((Bool.and_eq_true _ _).mp (hpaired z)).1
    have hne : rOf x ≠ piOf x := (blockPi_ne_self (hpaired x)).symm
    have hblk : (piOf x).val / L = (rOf x).val / L := blockPi_same_block (hpaired x)
    rcases hfree (rOf x) (piOf x) (aOf x) (aOf y) (aOf z) hne hblk hsum hAx hAsy hArz hAsx hAry with ⟨ha12, ha23⟩
    have hxy : lp.get x = lp.get y := Prod.ext hry_eq.symm ha12
    have hyz : lp.get y = lp.get z := Prod.ext (hry_eq.trans hrz_eq.symm) ha23
    exact ⟨list_nodup_get_inj (listPaired_nodup M L 3 n A) hxy,
           list_nodup_get_inj (listPaired_nodup M L 3 n A) hyz⟩
  let P₁ : Fin (M * (L - 1)) → Fin N → Fin N → Bool := fun e y z =>
    decide (edgeOf y = e) && decide ((rOf z).val = (decodeEdgeVal L e.val).1)
  have hP₁ : ∀ x y z, Φ x y z = P₁ (edgeOf x) y z := by
    intro x y z
    dsimp only [Φ, P₁, edgeOf]
    rw [decodeEdgeVal_edgeCode hL (blockPi_same_block (hpaired x)) (blockPi_ne_self (hpaired x))]
    have h2 : decide (rOf z = rOf x) = decide ((rOf z).val = (rOf x).val) := by
      by_cases h : rOf z = rOf x
      · simp [h]
      · have hv : (rOf z).val ≠ (rOf x).val := fun hv => h (Fin.ext hv); simp [h, hv]
    rw [h2]
  have hpaired_le := weighted_srank_master isPrime_3 (fpOne 3 (by decide)) n d₁ d₂ d₃ hdeg N aOf Φ
    hΦ_diag hc_diag hoff
    (M * (L - 1)) (M * (L - 1)) M
    edgeOf P₁ hP₁
    edgeOf (fun e x z => decide (e = edgeOf x) && decide (rOf z = rOf x)) (fun _ _ _ => rfl)
    rOf (fun r x y => decide (edgeOf y = edgeOf x) && decide (r = rOf x)) (fun _ _ _ => rfl)
  have hsplit := cardA_eq_unpaired_add_paired M L 3 n A
  have hunp := card_unpaired_le M L 3 n (by omega) A
  have hpl : (listPaired M L 3 n A).length ≤
      (M * (L - 1)) * M_p 3 n d₁ + (M * (L - 1)) * M_p 3 n d₂ + M * M_p 3 n d₃ := hpaired_le
  omega

/-- **THEOREM C — ELEMENTARY ZERO-FOX–LOVÁSZ SLICE-RANK BOUND FOR `6-AP`-FREE SETS**
    (3 heavy coordinates `M*(L-1)` — explicit for ALL `n ≥ 1`, ZERO removal lemma!):
      `|A| ≤ numBlocks M L * 3^n + M * (L - 1) * (M_p 3 n d₁ + M_p 3 n d₂ + M_p 3 n d₃)`! -/
theorem block6APFree_elementary_bound (M L n d₁ d₂ d₃ : Nat) (hL : 2 ≤ L)
    (hdeg : 2 * n ≤ d₁ + d₂ + d₃ + 2)
    (A : Fin M → (Fin n → Fin 3) → Bool)
    (hfree : Block6APFree M L n A) :
    (listA M 3 n A).length ≤
      numBlocks M L * 3 ^ n +
      (M * (L - 1)) * M_p 3 n d₁ + (M * (L - 1)) * M_p 3 n d₂ + (M * (L - 1)) * M_p 3 n d₃ := by
  let lp := listPaired M L 3 n A
  let N := lp.length
  let rOf : Fin N → Fin M := fun x => (lp.get x).1
  let aOf : Fin N → (Fin n → Fin 3) := fun x => (lp.get x).2
  let piOf : Fin N → Fin M := fun x => blockPi M L 3 n A (aOf x) (rOf x)
  have hpaired : ∀ x : Fin N, isPaired M L 3 n A (rOf x) (aOf x) = true :=
    fun x => listPaired_mem_iff.mp (List.get_mem lp x)
  let edgeOf : Fin N → Fin (M * (L - 1)) := fun x => edgeCode hL (rOf x) (piOf x)
  let Φ : Fin N → Fin N → Fin N → Bool := fun x y z =>
    decide (edgeOf y = edgeOf x) && decide (edgeOf z = edgeOf x)
  have hΦ_diag : ∀ x : Fin N, Φ x x x = true := fun x => by simp [Φ]
  have hc_diag : ∀ x : Fin N, ∀ t : Fin n,
      (fpAdd (aOf x t) (fpAdd (fpMul (fpOne 3 (by decide)) (aOf x t)) (aOf x t))).val = 0 := by
    intro x t; rw [fpOne_mul (by decide)]; have := (aOf x t).isLt
    show ((aOf x t).val + ((aOf x t).val + (aOf x t).val) % 3) % 3 = 0; omega
  have hoff : ∀ x y z : Fin N, Φ x y z = true →
      (∀ t : Fin n, (fpAdd (aOf x t) (fpAdd (fpMul (fpOne 3 (by decide)) (aOf y t)) (aOf z t))).val = 0) →
      x = y ∧ y = z := by
    intro x y z hφ hlin
    have hparts := (Bool.and_eq_true _ _).mp hφ
    have hyx := (edgeCode_eq_iff hL
      (blockPi_same_block (hpaired y)) (blockPi_ne_self (hpaired y))
      (blockPi_same_block (hpaired x)) (blockPi_ne_self (hpaired x))).mp (of_decide_eq_true hparts.1)
    have hzx := (edgeCode_eq_iff hL
      (blockPi_same_block (hpaired z)) (blockPi_ne_self (hpaired z))
      (blockPi_same_block (hpaired x)) (blockPi_ne_self (hpaired x))).mp (of_decide_eq_true hparts.2)
    have hsum : ∀ t : Fin n, (fpAdd (aOf x t) (fpAdd (aOf y t) (aOf z t))).val = 0 := by
      intro t; have ht := hlin t; rwa [fpOne_mul (by decide)] at ht
    have hAx : A (rOf x) (aOf x) = true := ((Bool.and_eq_true _ _).mp (hpaired x)).1
    have hAsx : A (piOf x) (aOf x) = true := blockPi_mem_A (hpaired x)
    have hAsy : A (piOf x) (aOf y) = true := by dsimp only [piOf]; rw [← hyx.2]; exact blockPi_mem_A (hpaired y)
    have hAry : A (rOf x) (aOf y) = true := by rw [← hyx.1]; exact ((Bool.and_eq_true _ _).mp (hpaired y)).1
    have hArz : A (rOf x) (aOf z) = true := by rw [← hzx.1]; exact ((Bool.and_eq_true _ _).mp (hpaired z)).1
    have hAsz : A (piOf x) (aOf z) = true := by dsimp only [piOf]; rw [← hzx.2]; exact blockPi_mem_A (hpaired z)
    have hne : rOf x ≠ piOf x := (blockPi_ne_self (hpaired x)).symm
    have hblk : (piOf x).val / L = (rOf x).val / L := blockPi_same_block (hpaired x)
    rcases hfree (rOf x) (piOf x) (aOf x) (aOf y) (aOf z) hne hblk hsum hAx hAsy hArz hAsx hAry hAsz with ⟨ha12, ha23⟩
    have hxy : lp.get x = lp.get y := Prod.ext hyx.1.symm ha12
    have hyz : lp.get y = lp.get z := Prod.ext (hyx.1.trans hzx.1.symm) ha23
    exact ⟨list_nodup_get_inj (listPaired_nodup M L 3 n A) hxy,
           list_nodup_get_inj (listPaired_nodup M L 3 n A) hyz⟩
  have hpaired_le := weighted_srank_master isPrime_3 (fpOne 3 (by decide)) n d₁ d₂ d₃ hdeg N aOf Φ
    hΦ_diag hc_diag hoff
    (M * (L - 1)) (M * (L - 1)) (M * (L - 1))
    edgeOf (fun e y z => decide (edgeOf y = e) && decide (edgeOf z = e)) (fun _ _ _ => rfl)
    edgeOf (fun e x z => decide (e = edgeOf x) && decide (edgeOf z = edgeOf x)) (fun _ _ _ => rfl)
    edgeOf (fun e x y => decide (edgeOf y = edgeOf x) && decide (e = edgeOf x)) (fun _ _ _ => rfl)
  have hsplit := cardA_eq_unpaired_add_paired M L 3 n A
  have hunp := card_unpaired_le M L 3 n (by omega) A
  have hpl : (listPaired M L 3 n A).length ≤
      (M * (L - 1)) * M_p 3 n d₁ + (M * (L - 1)) * M_p 3 n d₂ + (M * (L - 1)) * M_p 3 n d₃ := hpaired_le
  omega

/-- Direct `(ℤ/6ℤ)^n` specializations of Theorems A, B, C! -/
theorem r4_z6_asymmetric_slice_rank_bound (n L d₁ d₂ d₃ : Nat) (hL : 2 ≤ L)
    (hdeg : 2 * n ≤ d₁ + d₂ + d₃ + 2) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 4 A) :
    cardZMod 6 n A ≤
      numBlocks (2 ^ n) L * 3 ^ n +
      (2 ^ n * (L - 1)) * M_p 3 n d₁ + 2 ^ n * M_p 3 n d₂ + 2 ^ n * M_p 3 n d₃ := by
  rw [card_z6_eq_card_product]
  exact block4APFree_asymmetric_bound (2 ^ n) L n d₁ d₂ d₃ hL hdeg _
    (proper4APFree_z6_to_block n L A hfree)

theorem r5_z6_asymmetric_slice_rank_bound (n L d₁ d₂ d₃ : Nat) (hL : 2 ≤ L)
    (hdeg : 2 * n ≤ d₁ + d₂ + d₃ + 2) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 5 A) :
    cardZMod 6 n A ≤
      numBlocks (2 ^ n) L * 3 ^ n +
      (2 ^ n * (L - 1)) * M_p 3 n d₁ + (2 ^ n * (L - 1)) * M_p 3 n d₂ + 2 ^ n * M_p 3 n d₃ := by
  rw [card_z6_eq_card_product]
  exact block5APFree_asymmetric_bound (2 ^ n) L n d₁ d₂ d₃ hL hdeg _
    (proper5APFree_z6_to_block n L A hfree)

theorem r6_z6_elementary_slice_rank_bound (n L d₁ d₂ d₃ : Nat) (hL : 2 ≤ L)
    (hdeg : 2 * n ≤ d₁ + d₂ + d₃ + 2) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 6 A) :
    cardZMod 6 n A ≤
      numBlocks (2 ^ n) L * 3 ^ n +
      (2 ^ n * (L - 1)) * M_p 3 n d₁ + (2 ^ n * (L - 1)) * M_p 3 n d₂ + (2 ^ n * (L - 1)) * M_p 3 n d₃ := by
  rw [card_z6_eq_card_product]
  exact block6APFree_elementary_bound (2 ^ n) L n d₁ d₂ d₃ hL hdeg _
    (proper6APFree_z6_to_block n L A hfree)

/-! ### 5. Universal All-Odd-Prime Generalization: Odd-Step 3-AP-Free Subsets of `(ℤ/(2p)ℤ)^n` -/

/-- For ANY odd prime `p ≥ 3`, a subset `A ⊆ Fin M × 𝔽_p^n` avoids **proper odd-step 3-APs**
    within blocks of size `L` iff for no distinct `r ≠ s` in the same block and no distinct
    `a₁, a₂, a₃ ∈ 𝔽_p^n` with `a₁ - 2 a₂ + a₃ = 0` do `(r, a₁), (s, a₂), (r, a₃)` all lie in `A`.
    (Full fibers `{r} × 𝔽_p^n` of size `p^n` remain completely allowed!) -/
def BlockOddStep3APFree (p M L n : Nat) (hp : IsPrime p) (A : Fin M → (Fin n → Fin p) → Bool) : Prop :=
  let c : Fin p := ⟨p - 2, by have := hp.1; omega⟩
  ∀ (r s : Fin M) (a₁ a₂ a₃ : Fin n → Fin p),
    r ≠ s → s.val / L = r.val / L →
    (∀ t : Fin n, (fpAdd (a₁ t) (fpAdd (fpMul c (a₂ t)) (a₃ t))).val = 0) →
    A r a₁ = true → A s a₂ = true → A r a₃ = true →
    a₁ = a₂ ∧ a₂ = a₃

/-- **THEOREM D — ALL-ODD-PRIME COSET-DERANGEMENT ASYMMETRIC SLICE-RANK BOUND**:
    For EVERY odd prime `p ≥ 3`, EVERY `M`, `L ≥ 2`, `n`, and EVERY asymmetric degree triple
    `(p - 1) * n ≤ d₁ + d₂ + d₃ + 2`:
      `|A| ≤ numBlocks M L * p^n + M * (L - 1) * M_p p n d₁ + M * M_p p n d₂ + M * M_p p n d₃`! -/
theorem oddPrime_oddStep3APFree_asymmetric_bound (p M L n d₁ d₂ d₃ : Nat)
    (hp : IsPrime p) (hp3 : 3 ≤ p) (hL : 2 ≤ L)
    (hdeg : (p - 1) * n ≤ d₁ + d₂ + d₃ + 2)
    (A : Fin M → (Fin n → Fin p) → Bool)
    (hfree : BlockOddStep3APFree p M L n hp A) :
    (listA M p n A).length ≤
      numBlocks M L * p ^ n +
      (M * (L - 1)) * M_p p n d₁ + M * M_p p n d₂ + M * M_p p n d₃ := by
  let c : Fin p := ⟨p - 2, by omega⟩
  let lp := listPaired M L p n A
  let N := lp.length
  let rOf : Fin N → Fin M := fun x => (lp.get x).1
  let aOf : Fin N → (Fin n → Fin p) := fun x => (lp.get x).2
  let piOf : Fin N → Fin M := fun x => blockPi M L p n A (aOf x) (rOf x)
  have hpaired : ∀ x : Fin N, isPaired M L p n A (rOf x) (aOf x) = true :=
    fun x => listPaired_mem_iff.mp (List.get_mem lp x)
  let Φ : Fin N → Fin N → Fin N → Bool := fun x y z =>
    decide (piOf y = piOf x) && decide (rOf z = rOf x)
  have hΦ_diag : ∀ x : Fin N, Φ x x x = true := fun x => by simp [Φ]
  have hc_diag : ∀ x : Fin N, ∀ t : Fin n,
      (fpAdd (aOf x t) (fpAdd (fpMul c (aOf x t)) (aOf x t))).val = 0 := by
    intro x t
    show ((aOf x t).val + (((p - 2) * (aOf x t).val) % p + (aOf x t).val) % p) % p = 0
    rw [Nat.add_mod_mod, Nat.add_comm (((p - 2) * (aOf x t).val) % p), ← Nat.add_assoc, Nat.add_mod_mod]
    have heq : (aOf x t).val + (aOf x t).val + (p - 2) * (aOf x t).val = p * (aOf x t).val := by
      have h1 : 2 + (p - 2) = p := by omega
      have h2 : (2 + (p - 2)) * (aOf x t).val = 2 * (aOf x t).val + (p - 2) * (aOf x t).val :=
        Nat.add_mul 2 (p - 2) (aOf x t).val
      rw [h1] at h2
      omega
    rw [heq, Nat.mul_mod_right]
  have hoff : ∀ x y z : Fin N, Φ x y z = true →
      (∀ t : Fin n, (fpAdd (aOf x t) (fpAdd (fpMul c (aOf y t)) (aOf z t))).val = 0) →
      x = y ∧ y = z := by
    intro x y z hφ hlin
    have hparts := (Bool.and_eq_true _ _).mp hφ
    have hpi_eq : piOf y = piOf x := of_decide_eq_true hparts.1
    have hrz_eq : rOf z = rOf x := of_decide_eq_true hparts.2
    have hAx : A (rOf x) (aOf x) = true := ((Bool.and_eq_true _ _).mp (hpaired x)).1
    have hAsy : A (piOf x) (aOf y) = true := by rw [← hpi_eq]; exact blockPi_mem_A (hpaired y)
    have hArz : A (rOf x) (aOf z) = true := by rw [← hrz_eq]; exact ((Bool.and_eq_true _ _).mp (hpaired z)).1
    have hne : rOf x ≠ piOf x := (blockPi_ne_self (hpaired x)).symm
    have hblk : (piOf x).val / L = (rOf x).val / L := blockPi_same_block (hpaired x)
    rcases hfree (rOf x) (piOf x) (aOf x) (aOf y) (aOf z) hne hblk hlin hAx hAsy hArz with ⟨ha12, ha23⟩
    have hrx_y : rOf y = rOf x := by
      have hpy' : isPaired M L p n A (rOf y) (aOf x) = true := ha12 ▸ hpaired y
      have hpi' : blockPi M L p n A (aOf x) (rOf y) = blockPi M L p n A (aOf x) (rOf x) := by
        simpa only [piOf, ha12] using hpi_eq
      exact blockPi_inj hpy' (hpaired x) hpi'
    have hxy : lp.get x = lp.get y := Prod.ext hrx_y.symm ha12
    have hyz : lp.get y = lp.get z := Prod.ext (hrx_y.trans hrz_eq.symm) ha23
    exact ⟨list_nodup_get_inj (listPaired_nodup M L p n A) hxy,
           list_nodup_get_inj (listPaired_nodup M L p n A) hyz⟩
  let φ₁ : Fin N → Fin (M * (L - 1)) := fun x => edgeCode hL (rOf x) (piOf x)
  let P₁ : Fin (M * (L - 1)) → Fin N → Fin N → Bool := fun e y z =>
    let rs := decodeEdgeVal L e.val
    decide ((piOf y).val = rs.2) && decide ((rOf z).val = rs.1)
  have hP₁ : ∀ x y z, Φ x y z = P₁ (φ₁ x) y z := by
    intro x y z
    dsimp only [Φ, P₁, φ₁]
    rw [decodeEdgeVal_edgeCode hL (blockPi_same_block (hpaired x)) (blockPi_ne_self (hpaired x))]
    have h1 : decide (piOf y = piOf x) = decide ((piOf y).val = (piOf x).val) := by
      by_cases h : piOf y = piOf x
      · simp [h]
      · have hv : (piOf y).val ≠ (piOf x).val := fun hv => h (Fin.ext hv); simp [h, hv]
    have h2 : decide (rOf z = rOf x) = decide ((rOf z).val = (rOf x).val) := by
      by_cases h : rOf z = rOf x
      · simp [h]
      · have hv : (rOf z).val ≠ (rOf x).val := fun hv => h (Fin.ext hv); simp [h, hv]
    rw [h1, h2]
  have hpaired_le := weighted_srank_master hp c n d₁ d₂ d₃ hdeg N aOf Φ
    hΦ_diag hc_diag hoff
    (M * (L - 1)) M M
    φ₁ P₁ hP₁
    piOf (fun s x z => decide (s = piOf x) && decide (rOf z = rOf x)) (fun _ _ _ => rfl)
    rOf (fun r x y => decide (piOf y = piOf x) && decide (r = rOf x)) (fun _ _ _ => rfl)
  have hsplit := cardA_eq_unpaired_add_paired M L p n A
  have hunp := card_unpaired_le M L p n (by omega) A
  have hpl : (listPaired M L p n A).length ≤
      (M * (L - 1)) * M_p p n d₁ + M * M_p p n d₂ + M * M_p p n d₃ := hpaired_le
  omega

/-! ### 6. Universal Coset Reduction to ALL Moduli `6 * t` (`t ≥ 1`) & Non-Abelian 2-Torsion Groups -/

/-- **THEOREM E — ALL MODULI `6t` COSET REDUCTION (`t ≥ 1`)**:
    Every proper `k`-AP-free subset `A ⊆ (ℤ/(6t)ℤ)^n` partitions into `t^n` affine cosets
    of `t • (ℤ/(6t)ℤ)^n ≅ (ℤ/6ℤ)^n`, each proper `k`-AP-free!
    Hence if `r_k((ℤ/6ℤ)^n) ≤ B`, then `|A| ≤ t^n * B` for EVERY `t ≥ 1`! -/
theorem mod6t_coset_reduction (t n k B : Nat) (ht : 1 ≤ t)
    (h6 : ∀ S : ZModVec 6 n → Bool, IsProperKAPFree (by decide) k S → cardZMod 6 n S ≤ B)
    (A : ZModVec (6 * t) n → Bool)
    (hfree : IsProperKAPFree (by omega : 0 < 6 * t) k A) :
    cardZMod (6 * t) n A ≤ t ^ n * B := by
  have hpos6t : 0 < 6 * t := by omega
  -- Decompose every `x ∈ (ℤ/(6t)ℤ)^n` uniquely as `u + t * y` with `u ∈ {0..t-1}^n`, `y ∈ {0..5}^n`!
  let toPair : ZModVec (6 * t) n → ZModVec t n × ZModVec 6 n := fun x =>
    (fun i => ⟨(x i).val % t, Nat.mod_lt _ (by omega)⟩,
     fun i => ⟨(x i).val / t, (Nat.div_lt_iff_lt_mul (by omega)).mpr (x i).isLt⟩)
  let fromPair : ZModVec t n × ZModVec 6 n → ZModVec (6 * t) n := fun uy =>
    fun i => ⟨(uy.1 i).val + t * (uy.2 i).val, by
      have hu := (uy.1 i).isLt; have hy := (uy.2 i).isLt
      have h1 : t * (uy.2 i).val + t = t * ((uy.2 i).val + 1) := by rw [Nat.mul_succ]
      have h2 : t * ((uy.2 i).val + 1) ≤ t * 6 := Nat.mul_le_mul_left t hy
      have h3 : t * 6 = 6 * t := Nat.mul_comm t 6
      omega⟩
  have hleft : ∀ x : ZModVec (6 * t) n, fromPair (toPair x) = x := by
    intro x; funext i; apply Fin.ext
    dsimp only [fromPair, toPair]
    rw [Nat.add_comm]; exact Nat.div_add_mod (x i).val t
  have hright : ∀ uy : ZModVec t n × ZModVec 6 n, toPair (fromPair uy) = uy := by
    intro ⟨u, y⟩
    have h1 : (fun i => (⟨((u i).val + t * (y i).val) % t, Nat.mod_lt _ (by omega)⟩ : Fin t)) = u := by
      funext i; apply Fin.ext; dsimp only
      rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (u i).isLt]
    have h2 : (fun i => (⟨((u i).val + t * (y i).val) / t,
                (Nat.div_lt_iff_lt_mul (by omega)).mpr (fromPair (u, y) i).isLt⟩ : Fin 6)) = y := by
      funext i; apply Fin.ext
      dsimp only
      rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (u i).isLt, Nat.zero_add]
    exact Prod.ext h1 h2
  have hslice_free : ∀ u : ZModVec t n, IsProperKAPFree (by decide) k (fun y => A (fromPair (u, y))) := by
    intro u ⟨x, d, hmem, hdist⟩
    apply hfree
    let x' : ZModVec (6 * t) n := fromPair (u, x)
    let d' : ZModVec (6 * t) n := fun i => ⟨t * (d i).val,
      Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (d i).isLt (by omega)) (Nat.mul_comm t 6)⟩
    have hpt_eq : ∀ j : Nat, zmodAdd hpos6t x' (zmodScale hpos6t j d') =
        fromPair (u, zmodAdd (by decide) x (zmodScale (by decide) j d)) := by
      intro j; funext i; apply Fin.ext
      dsimp only [zmodAdd, zmodScale, x', d', fromPair]
      have hu := (u i).isLt; have hx := (x i).isLt; have hd := (d i).isLt
      have hmod1 : (j * (t * (d i).val)) % (6 * t) = t * ((j * (d i).val) % 6) := by
        rw [← Nat.mul_assoc, Nat.mul_comm j t, Nat.mul_assoc, Nat.mul_comm 6 t, Nat.mul_mod_mul_left]
      rw [hmod1]
      have hsum : (u i).val + t * (x i).val + t * ((j * (d i).val) % 6) =
                  (u i).val + t * ((x i).val + (j * (d i).val) % 6) := by
        rw [Nat.add_assoc, ← Nat.mul_add]
      rw [hsum]
      let S := (x i).val + (j * (d i).val) % 6
      have hdm : 6 * (S / 6) + S % 6 = S := Nat.div_add_mod S 6
      have hrem : ((u i).val + t * S) % (6 * t) = (u i).val + t * (S % 6) := by
        have hrew : (u i).val + t * S = (u i).val + t * (S % 6) + (S / 6) * (6 * t) := by
          calc (u i).val + t * S
              = (u i).val + t * (6 * (S / 6) + S % 6) := by rw [hdm]
            _ = (u i).val + (t * (6 * (S / 6)) + t * (S % 6)) := by rw [Nat.mul_add]
            _ = (u i).val + t * (S % 6) + (S / 6) * (6 * t) := by
                have : t * (6 * (S / 6)) = (S / 6) * (6 * t) := by ac_rfl
                omega
        rw [hrew, Nat.add_mul_mod_self_right]
        apply Nat.mod_eq_of_lt
        have hS6 : S % 6 < 6 := Nat.mod_lt S (by decide)
        have h1 : t * (S % 6) + t = t * (S % 6 + 1) := by rw [Nat.mul_succ]
        have h2 : t * (S % 6 + 1) ≤ t * 6 := Nat.mul_le_mul_left t hS6
        have h3 : t * 6 = 6 * t := Nat.mul_comm t 6
        omega
      exact hrem
    refine ⟨x', d', fun j => ?_, fun i j hij heq => ?_⟩
    · rw [hpt_eq j.val]; exact hmem j
    · rw [hpt_eq i.val, hpt_eq j.val] at heq
      have h2 := congrArg (fun p => (toPair p).2) heq
      rw [hright, hright] at h2
      exact hdist i j hij h2
  -- Sum the coset bounds over `allExps t n` (`length = t^n`)!
  let paired := (allExps t n).flatMap (fun u => ((allExps 6 n).filter (fun y => A (fromPair (u, y)))).map (fun y => fromPair (u, y)))
  have hlen_paired : paired.length ≤ t ^ n * B := by
    have h1 := length_flatMap_le (allExps t n)
      (fun u => ((allExps 6 n).filter (fun y => A (fromPair (u, y)))).map (fun y => fromPair (u, y))) B
      (fun u _ => by rw [List.length_map]; exact h6 _ (hslice_free u))
    rwa [allExps_length t n] at h1
  -- Every element of `(allExps (6 * t) n).filter A` lies in `paired`!
  have hsub : ∀ x, x ∈ (allExps (6 * t) n).filter A → x ∈ paired := by
    intro x hx
    have hAx := (List.mem_filter.mp hx).2
    dsimp only [paired]
    refine List.mem_flatMap.mpr ⟨(toPair x).1, allExps_mem _, ?_⟩
    refine List.mem_map.mpr ⟨(toPair x).2, List.mem_filter.mpr ⟨allExps_mem _, ?_⟩, hleft x⟩
    change A (fromPair (toPair x)) = true
    rw [hleft x]; exact hAx
  -- Nodup sublist length bound!
  have hall_nd : ∀ m k : Nat, (allExps m k).Nodup := by
    intro m k; induction k with
    | zero => simp [allExps]
    | succ k ih =>
      have hfm : ∀ l : List (Fin m), l.Nodup → (l.flatMap (fun d => (allExps m k).map (vecCons d))).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons d tl ihtl =>
          intro hnd; rw [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ihtl (List.nodup_cons.mp hnd).2, ?_⟩
          · have hmap : ∀ l' : List (Fin k → Fin m), l'.Nodup → (l'.map (vecCons d)).Nodup := by
              intro l'; induction l' with
              | nil => intro _; exact List.nodup_nil
              | cons u tu ihu =>
                intro hnd'; rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ihu (List.nodup_cons.mp hnd').2⟩
                rcases List.mem_map.mp hm with ⟨v, hv, hvu⟩
                exact (List.nodup_cons.mp hnd').1 ((funext (fun i => congrFun hvu i.succ) : v = u) ▸ hv)
            exact hmap (allExps m k) ih
          · intro x hx y hy hxy; subst hxy
            rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
            rcases List.mem_flatMap.mp hy with ⟨d', hd', hy'⟩
            rcases List.mem_map.mp hy' with ⟨v, _, hvu⟩
            have hdd : d' = d := congrFun hvu ⟨0, Nat.succ_pos k⟩
            exact (List.nodup_cons.mp hnd).1 (hdd ▸ hd')
      exact hfm (List.finRange m) (List.nodup_finRange m)
  have hlen_le : ∀ (l₁ l₂ : List (ZModVec (6 * t) n)), l₁.Nodup → (∀ z, z ∈ l₁ → z ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁; induction l₁ with
    | nil => intros; exact Nat.zero_le _
    | cons a tl ih =>
      intro l₂ hnd hs
      have ha : a ∈ l₂ := hs a (List.mem_cons_self ..)
      have hat : a ∉ tl := (List.nodup_cons.mp hnd).1
      have htl : tl.Nodup := (List.nodup_cons.mp hnd).2
      have hs' : ∀ z, z ∈ tl → z ∈ l₂.erase a := fun z hz =>
        (List.mem_erase_of_ne (fun h => hat (by subst h; exact hz))).mpr (hs z (List.mem_cons_of_mem _ hz))
      have hih := ih (l₂.erase a) htl hs'
      have her : (l₂.erase a).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
      simp only [List.length_cons]; omega
  exact Nat.le_trans (hlen_le _ paired ((hall_nd (6 * t) n).filter A) hsub) hlen_paired

/-- **THEOREM F — NON-ABELIAN 2-TORSION GROUP EXTENSION**:
    For ANY finite group `(G, mul, inv, one)` (abelian or non-abelian!) of size `M = q * L`
    partitioned into `q` coset blocks of size `L` whose intra-block ratios `r⁻¹ * s` have order 2
    (i.e. `(r⁻¹ * s) * (r⁻¹ * s) = one`), every proper 4-AP-free subset of `G × 𝔽₃^n`
    (with progression `(x, x*d, x*d², x*d³)`) satisfies the EXACT SAME asymmetric slice-rank bound! -/
structure FiniteGroup2TorsionBlocks (M L : Nat) where
  mul : Fin M → Fin M → Fin M
  inv : Fin M → Fin M
  one : Fin M
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_inv_cancel_left : ∀ a b, mul a (mul (inv a) b) = b
  block_order_two : ∀ r s : Fin M, s.val / L = r.val / L →
    mul (mul (inv r) s) (mul (inv r) s) = one

theorem nonabelian_group_f3_r4_asymmetric_bound {M L n d₁ d₂ d₃ : Nat}
    (hL : 2 ≤ L) (hdeg : 2 * n ≤ d₁ + d₂ + d₃ + 2)
    (G : FiniteGroup2TorsionBlocks M L)
    (A : Fin M → (Fin n → Fin 3) → Bool)
    (hfree : ∀ (r d : Fin M) (a da : Fin n → Fin 3),
      d ≠ G.one → (∃ t, (da t).val ≠ 0) →
      let r1 := G.mul r d
      let r2 := G.mul r1 d
      let r3 := G.mul r2 d
      let a1 := fun t => fpAdd (a t) (da t)
      let a2 := fun t => fpAdd (a1 t) (da t)
      let a3 := fun t => fpAdd (a2 t) (da t)
      ¬(A r a = true ∧ A r1 a1 = true ∧ A r2 a2 = true ∧ A r3 a3 = true)) :
    (listA M 3 n A).length ≤
      numBlocks M L * 3 ^ n +
      (M * (L - 1)) * M_p 3 n d₁ + M * M_p 3 n d₂ + M * M_p 3 n d₃ := by
  apply block4APFree_asymmetric_bound M L n d₁ d₂ d₃ hL hdeg A
  intro r s a₁ a₂ a₃ hrs hblk hsum h0 h1 h2 h3
  by_cases heq : a₁ = a₂ ∧ a₂ = a₃
  · exact heq
  · exfalso
    have hdic := f3_sum_zero_eq_dichotomy hsum
    have h12 : a₁ ≠ a₂ := fun h => heq ⟨h, hdic.1 h⟩
    let d := G.mul (G.inv r) s
    have hd_ne : d ≠ G.one := by
      intro hd1
      have hsr : s = r := by
        calc s = G.mul r d := (G.mul_inv_cancel_left r s).symm
          _ = G.mul r G.one := by rw [hd1]
          _ = r := G.mul_one r
      exact hrs hsr.symm
    let da : Fin n → Fin 3 := fun t => fpSub (a₂ t) (a₁ t)
    have hda_nz : ∃ t : Fin n, (da t).val ≠ 0 := by
      have aux : ∀ k : Nat, k ≤ n → (∃ t : Fin n, t.val < k ∧ (da t).val ≠ 0) ∨ (∀ t : Fin n, t.val < k → a₁ t = a₂ t) := by
        intro k; induction k with
        | zero => intro _; exact Or.inr (fun t ht => by omega)
        | succ k ih =>
          intro hk
          by_cases hnz : (da ⟨k, hk⟩).val ≠ 0
          · exact Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hnz⟩
          · rcases ih (by omega) with ⟨t, ht, htn⟩ | hall
            · exact Or.inl ⟨t, by omega, htn⟩
            · refine Or.inr (fun t ht => ?_)
              by_cases htk : t.val = k
              · have htf : t = ⟨k, hk⟩ := Fin.ext htk
                rw [htf]; apply Fin.ext
                dsimp only [da, fpSub, fpAdd, fpNeg] at hnz
                have ha1 := (a₁ ⟨k, hk⟩).isLt; have ha2 := (a₂ ⟨k, hk⟩).isLt
                omega
              · exact hall t (by omega)
      rcases aux n (Nat.le_refl n) with ⟨t, _, htn⟩ | hall
      · exact ⟨t, htn⟩
      · exact absurd (funext (fun t => hall t t.isLt)) h12
    have hr1 : G.mul r d = s := G.mul_inv_cancel_left r s
    have hr2 : G.mul s d = r := by
      rw [← hr1, G.mul_assoc, G.block_order_two r s hblk, G.mul_one]
    have hr3 : G.mul r d = s := hr1
    have ha1_eq : (fun t => fpAdd (a₁ t) (da t)) = a₂ := by
      funext t; apply Fin.ext; dsimp only [da, fpSub, fpAdd, fpNeg]
      have := (a₁ t).isLt; have := (a₂ t).isLt; omega
    have ha2_eq : (fun t => fpAdd (fpAdd (a₁ t) (da t)) (da t)) = a₃ := by
      funext t; apply Fin.ext
      have ht := hsum t; dsimp only [fpAdd] at ht
      dsimp only [da, fpSub, fpAdd, fpNeg]
      have := (a₁ t).isLt; have := (a₂ t).isLt; have := (a₃ t).isLt; omega
    have ha3_eq : (fun t => fpAdd (fpAdd (fpAdd (a₁ t) (da t)) (da t)) (da t)) = a₁ := by
      funext t; apply Fin.ext
      dsimp only [da, fpSub, fpAdd, fpNeg]
      have := (a₁ t).isLt; have := (a₂ t).isLt; omega
    apply hfree r d a₁ da hd_ne hda_nz
    dsimp only
    rw [hr1, hr2, hr3, ha1_eq, ha2_eq, ha3_eq]
    exact ⟨h0, h1, h2, h3⟩

end CosetDerangementZ6.Z6AsymmetricBound
