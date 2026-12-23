/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.
Constructive block-derangement partition on `Fin M × (Fin n → Fin p)` and
exact injective coding of intra-block distinct pairs into `Fin (M * (L - 1))`.
Zero Mathlib, zero `Classical.choice`.
-/
import CosetDerangementZ6.FpSliceRank

namespace CosetDerangementZ6.BlockDerangement

open CosetDerangementZ6.FpSliceRank

/-! ### 1. Exact Size of `allExps p n` (`p^n`) and Cyclic Shift on Nodup Lists -/

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a, a ∈ l → (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
               hk a (List.mem_cons_self ..), ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))]
    rw [Nat.succ_mul, Nat.add_comm]

theorem allExps_length (p n : Nat) : (allExps p n).length = p ^ n := by
  induction n with
  | zero => simp [allExps]
  | succ n ih =>
    simp only [allExps]
    rw [length_flatMap_const (List.finRange p) _ (p ^ n) (fun _ _ => by rw [List.length_map, ih])]
    rw [List.length_finRange, Nat.pow_succ, Nat.mul_comm]

theorem allExps_mem {p n : Nat} (a : Fin n → Fin p) : a ∈ allExps p n := by
  induction n with
  | zero =>
    simp only [allExps, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [allExps, List.mem_flatMap]
    refine ⟨a ⟨0, Nat.succ_pos n⟩, List.mem_finRange _, ?_⟩
    refine List.mem_map.mpr ⟨fun i => a i.succ, ih _, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- Exact index of an element in a list (returns `0` if absent). -/
def indexOf {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | []     => 0
  | a :: t => if x = a then 0 else indexOf x t + 1

theorem indexOf_lt_length {α : Type} [DecidableEq α] {x : α} {l : List α} (h : x ∈ l) :
    indexOf x l < l.length := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [indexOf, List.length_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | ht
      · exact absurd rfl hxa
      · have := ih ht; omega

theorem get_indexOf {α : Type} [DecidableEq α] {x : α} {l : List α} (h : x ∈ l) :
    l.get ⟨indexOf x l, indexOf_lt_length h⟩ = x := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    by_cases hxa : x = a
    · subst hxa; simp [indexOf]
    · rcases List.mem_cons.mp h with rfl | ht
      · exact absurd rfl hxa
      · have hstep : indexOf x (a :: t) = indexOf x t + 1 := by simp [indexOf, hxa]
        have heq : (⟨indexOf x (a :: t), indexOf_lt_length h⟩ : Fin (a :: t).length) =
                   Fin.succ ⟨indexOf x t, indexOf_lt_length ht⟩ := Fin.ext hstep
        rw [heq]
        exact ih ht

theorem indexOf_get_of_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : Fin l.length) :
    indexOf (l.get i) l = i.val := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    cases i using Fin.cases with
    | zero => simp [indexOf]
    | succ j =>
      have hne : t.get j ≠ a := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.get_mem t j)
      change (if t.get j = a then 0 else indexOf (t.get j) t + 1) = j.val + 1
      simp only [hne, ↓reduceIte]
      rw [ih (List.nodup_cons.mp hnd).2 j]

/-- Constructive cyclic-shift derangement on any list `l` (shifts index `i ↦ (i + 1) % l.length`). -/
def cyclicNext {α : Type} [DecidableEq α] (l : List α) (x : α) : α :=
  if h : x ∈ l then
    let idx := indexOf x l
    let hpos : 0 < l.length := List.length_pos_of_mem h
    l.get ⟨(idx + 1) % l.length, Nat.mod_lt _ hpos⟩
  else x

theorem cyclicNext_mem {α : Type} [DecidableEq α] {l : List α} {x : α} (h : x ∈ l) :
    cyclicNext l x ∈ l := by
  unfold cyclicNext
  simp only [h, ↓reduceDIte]
  exact List.get_mem l _

theorem cyclicNext_ne_self {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (hlen : 2 ≤ l.length) {x : α} (h : x ∈ l) :
    cyclicNext l x ≠ x := by
  unfold cyclicNext
  simp only [h, ↓reduceDIte]
  intro heq
  have hget : l.get ⟨indexOf x l, indexOf_lt_length h⟩ = x := get_indexOf h
  have heq2 : l.get ⟨(indexOf x l + 1) % l.length, Nat.mod_lt _ (List.length_pos_of_mem h)⟩ =
              l.get ⟨indexOf x l, indexOf_lt_length h⟩ := heq.trans hget.symm
  have hinj := list_nodup_get_inj hnd heq2
  have hval := congrArg Fin.val hinj
  dsimp only at hval
  have hlt := indexOf_lt_length h
  by_cases hlast : indexOf x l + 1 < l.length
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · have heqL : indexOf x l + 1 = l.length := by omega
    rw [heqL, Nat.mod_self] at hval
    omega

theorem cyclicNext_inj {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (heq : cyclicNext l x = cyclicNext l y) :
    x = y := by
  unfold cyclicNext at heq
  simp only [hx, hy, ↓reduceDIte] at heq
  have hinj := list_nodup_get_inj hnd heq
  have hval := congrArg Fin.val hinj
  dsimp only at hval
  have hlx := indexOf_lt_length hx
  have hly := indexOf_lt_length hy
  have hidx_eq : indexOf x l = indexOf y l := by
    by_cases hx1 : indexOf x l + 1 < l.length
    · by_cases hy1 : indexOf y l + 1 < l.length
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hval; omega
      · have heqy : indexOf y l + 1 = l.length := by omega
        rw [Nat.mod_eq_of_lt hx1, heqy, Nat.mod_self] at hval; omega
    · have heqx : indexOf x l + 1 = l.length := by omega
      by_cases hy1 : indexOf y l + 1 < l.length
      · rw [heqx, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hval; omega
      · have heqy : indexOf y l + 1 = l.length := by omega
        omega
  have hxget := get_indexOf hx
  have hyget := get_indexOf hy
  rw [← hxget, ← hyget]
  congr 1
  exact Fin.ext hidx_eq

/-! ### 2. Block Partition on `Fin M × (Fin n → Fin p)` & Derangement Map `π` -/

/-- Number of blocks of size `≤ L` covering `Fin M`: `⌈M / L⌉ = (M + L - 1) / L`. -/
def numBlocks (M L : Nat) : Nat := (M + L - 1) / L

/-- Elements of `A` in block `j` at fiber coordinate `a ∈ 𝔽_p^n`. -/
def blockFiber (M L p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool)
    (a : Fin n → Fin p) (j : Nat) : List (Fin M) :=
  (List.finRange M).filter (fun r => decide (r.val / L = j) && A r a)

theorem blockFiber_nodup (M L p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool)
    (a : Fin n → Fin p) (j : Nat) :
    (blockFiber M L p n A a j).Nodup :=
  (List.nodup_finRange M).filter _

theorem mem_blockFiber_iff (M L p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool)
    (a : Fin n → Fin p) (j : Nat) (r : Fin M) :
    r ∈ blockFiber M L p n A a j ↔ r.val / L = j ∧ A r a = true := by
  simp [blockFiber, Bool.and_eq_true]

/-- Whether `(r, a) ∈ A` is paired (`|G_{a, block(r)}| ≥ 2`). -/
def isPaired (M L p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool)
    (r : Fin M) (a : Fin n → Fin p) : Bool :=
  A r a && decide (2 ≤ (blockFiber M L p n A a (r.val / L)).length)

/-- Constructive derangement `π_a(r)` within `blockFiber M L p n A a (r.val / L)`. -/
def blockPi (M L p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool)
    (a : Fin n → Fin p) (r : Fin M) : Fin M :=
  cyclicNext (blockFiber M L p n A a (r.val / L)) r

theorem blockPi_mem_A {M L p n : Nat} {A : Fin M → (Fin n → Fin p) → Bool}
    {r : Fin M} {a : Fin n → Fin p} (hp : isPaired M L p n A r a = true) :
    A (blockPi M L p n A a r) a = true := by
  have hA : A r a = true := (Bool.and_eq_true _ _).mp hp |>.1
  have hr : r ∈ blockFiber M L p n A a (r.val / L) :=
    (mem_blockFiber_iff M L p n A a (r.val / L) r).mpr ⟨rfl, hA⟩
  exact ((mem_blockFiber_iff M L p n A a (r.val / L) _).mp (cyclicNext_mem hr)).2

theorem blockPi_same_block {M L p n : Nat} {A : Fin M → (Fin n → Fin p) → Bool}
    {r : Fin M} {a : Fin n → Fin p} (hp : isPaired M L p n A r a = true) :
    (blockPi M L p n A a r).val / L = r.val / L := by
  have hA : A r a = true := (Bool.and_eq_true _ _).mp hp |>.1
  have hr : r ∈ blockFiber M L p n A a (r.val / L) :=
    (mem_blockFiber_iff M L p n A a (r.val / L) r).mpr ⟨rfl, hA⟩
  exact ((mem_blockFiber_iff M L p n A a (r.val / L) _).mp (cyclicNext_mem hr)).1

theorem blockPi_ne_self {M L p n : Nat} {A : Fin M → (Fin n → Fin p) → Bool}
    {r : Fin M} {a : Fin n → Fin p} (hp : isPaired M L p n A r a = true) :
    blockPi M L p n A a r ≠ r := by
  have hparts := (Bool.and_eq_true _ _).mp hp
  have hr : r ∈ blockFiber M L p n A a (r.val / L) :=
    (mem_blockFiber_iff M L p n A a (r.val / L) r).mpr ⟨rfl, hparts.1⟩
  have hlen : 2 ≤ (blockFiber M L p n A a (r.val / L)).length :=
    of_decide_eq_true hparts.2
  exact cyclicNext_ne_self (blockFiber_nodup M L p n A a (r.val / L)) hlen hr

theorem blockPi_inj {M L p n : Nat} {A : Fin M → (Fin n → Fin p) → Bool}
    {r₁ r₂ : Fin M} {a : Fin n → Fin p}
    (hp₁ : isPaired M L p n A r₁ a = true)
    (hp₂ : isPaired M L p n A r₂ a = true)
    (heq : blockPi M L p n A a r₁ = blockPi M L p n A a r₂) :
    r₁ = r₂ := by
  have hb₁ := blockPi_same_block hp₁
  have hb₂ := blockPi_same_block hp₂
  have hblk : r₁.val / L = r₂.val / L := by rw [← hb₁, heq, hb₂]
  have hA₁ : A r₁ a = true := ((Bool.and_eq_true _ _).mp hp₁).1
  have hA₂ : A r₂ a = true := ((Bool.and_eq_true _ _).mp hp₂).1
  have hr₁ : r₁ ∈ blockFiber M L p n A a (r₁.val / L) :=
    (mem_blockFiber_iff M L p n A a (r₁.val / L) r₁).mpr ⟨rfl, hA₁⟩
  have hr₂ : r₂ ∈ blockFiber M L p n A a (r₁.val / L) :=
    (mem_blockFiber_iff M L p n A a (r₁.val / L) r₂).mpr ⟨hblk.symm, hA₂⟩
  unfold blockPi at heq
  rw [← hblk] at heq
  exact cyclicNext_inj (blockFiber_nodup M L p n A a (r₁.val / L)) hr₁ hr₂ heq

/-! ### 3. Exact Cardinality Split `|A| = |A_unpaired| + |A_paired|` and `|A_unpaired| ≤ ⌈M/L⌉ * p^n` -/

/-- Canonical list of all elements `(r, a) ∈ Fin M × 𝔽_p^n`. -/
def allDomain (M p n : Nat) : List (Fin M × (Fin n → Fin p)) :=
  (allExps p n).flatMap (fun a => (List.finRange M).map (fun r => (r, a)))

/-- Elements of `A`, unpaired elements of `A`, and paired elements of `A`. -/
def listA (M p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool) : List (Fin M × (Fin n → Fin p)) :=
  (allDomain M p n).filter (fun ra => A ra.1 ra.2)

def listPaired (M L p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool) : List (Fin M × (Fin n → Fin p)) :=
  (listA M p n A).filter (fun ra => isPaired M L p n A ra.1 ra.2)

def listUnpaired (M L p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool) : List (Fin M × (Fin n → Fin p)) :=
  (listA M p n A).filter (fun ra => !isPaired M L p n A ra.1 ra.2)

theorem length_filter_split {α : Type} (l : List α) (pred : α → Bool) :
    l.length = (l.filter pred).length + (l.filter (fun x => !pred x)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hpa : pred a <;> simp <;> omega

theorem cardA_eq_unpaired_add_paired (M L p n : Nat) (A : Fin M → (Fin n → Fin p) → Bool) :
    (listA M p n A).length = (listUnpaired M L p n A).length + (listPaired M L p n A).length := by
  have h := length_filter_split (listA M p n A) (fun ra => isPaired M L p n A ra.1 ra.2)
  unfold listUnpaired listPaired
  omega

theorem listPaired_mem_iff {M L p n : Nat} {A : Fin M → (Fin n → Fin p) → Bool}
    {ra : Fin M × (Fin n → Fin p)} :
    ra ∈ listPaired M L p n A ↔ isPaired M L p n A ra.1 ra.2 = true := by
  simp only [listPaired, listA, allDomain, List.mem_filter, List.mem_flatMap, List.mem_map]
  constructor
  · intro h; exact h.2
  · intro hp
    have hA : A ra.1 ra.2 = true := ((Bool.and_eq_true _ _).mp hp).1
    refine ⟨⟨⟨ra.2, allExps_mem ra.2, ra.1, List.mem_finRange ra.1, rfl⟩, hA⟩, hp⟩

/-- Helper: `filter_flatMap` distributes cleanly! -/
theorem filter_flatMap {α β : Type} (l : List α) (f : α → List β) (pred : β → Bool) :
    (l.flatMap f).filter pred = l.flatMap (fun a => (f a).filter pred) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.filter_append, ih]

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a, a ∈ l → (f a).length ≤ k) :
    (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hk a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    rw [Nat.succ_mul]; omega

/-- **EXACT UNPAIRED BOUND**: `|A_unpaired| ≤ ⌈M / L⌉ * p^n` for every `L ≥ 1`! -/
theorem card_unpaired_le (M L p n : Nat) (hL : 1 ≤ L) (A : Fin M → (Fin n → Fin p) → Bool) :
    (listUnpaired M L p n A).length ≤ numBlocks M L * p ^ n := by
  unfold listUnpaired listA allDomain
  rw [List.filter_filter, filter_flatMap]
  -- For each `a : Fin n → Fin p`, at most `numBlocks M L` values of `r : Fin M` are unpaired!
  have hper_a : ∀ a : Fin n → Fin p,
      (((List.finRange M).map (fun r => (r, a))).filter
        (fun ra => (!isPaired M L p n A ra.1 ra.2) && A ra.1 ra.2)).length ≤ numBlocks M L := by
    intro a
    -- Define the list of unpaired `r : Fin M` for this `a`:
    let unpR : List (Fin M) := (List.finRange M).filter (fun r => A r a && decide ((blockFiber M L p n A a (r.val / L)).length < 2))
    have hlen_eq : (((List.finRange M).map (fun r => (r, a))).filter
        (fun ra => (!isPaired M L p n A ra.1 ra.2) && A ra.1 ra.2)).length = unpR.length := by
      have aux : ∀ l : List (Fin M),
          ((l.map (fun r => (r, a))).filter (fun ra => (!isPaired M L p n A ra.1 ra.2) && A ra.1 ra.2)).length =
          (l.filter (fun r => A r a && decide ((blockFiber M L p n A a (r.val / L)).length < 2))).length := by
        intro l
        induction l with
        | nil => rfl
        | cons r t ih =>
          simp only [List.map_cons, List.filter_cons]
          have hbe : ((!isPaired M L p n A r a) && A r a) =
                     (A r a && decide ((blockFiber M L p n A a (r.val / L)).length < 2)) := by
            unfold isPaired
            cases hA : A r a
            · simp
            · simp only [Bool.true_and, Bool.and_true]
              by_cases h2 : 2 ≤ (blockFiber M L p n A a (r.val / L)).length
              · have hnot : ¬((blockFiber M L p n A a (r.val / L)).length < 2) := by omega
                simp [h2, hnot]
              · have hlt : (blockFiber M L p n A a (r.val / L)).length < 2 := by omega
                simp [h2, hlt]
          rw [hbe]
          cases (A r a && decide ((blockFiber M L p n A a (r.val / L)).length < 2))
          · exact ih
          · simp [ih]
      exact aux (List.finRange M)
    rw [hlen_eq]
    -- Map `r ↦ ⟨r.val / L, _⟩ : Fin (numBlocks M L)` is INJECTIVE on `unpR`!
    have hdiv_lt : ∀ r : Fin M, r.val / L < numBlocks M L := by
      intro r
      unfold numBlocks
      have hpos : 0 < L := by omega
      have hrm : r.val + 1 ≤ M := r.isLt
      have hlt : r.val < ((M + L - 1) / L) * L := by
        have hdm := Nat.div_add_mod (M + L - 1) L
        have hmd := Nat.mod_lt (M + L - 1) hpos
        rw [Nat.mul_comm]
        omega
      exact (Nat.div_lt_iff_lt_mul hpos).mpr hlt
    let blkOf : Fin M → Fin (numBlocks M L) := fun r => ⟨r.val / L, hdiv_lt r⟩
    have hinj_unp : ∀ r₁ r₂ : Fin M, r₁ ∈ unpR → r₂ ∈ unpR → blkOf r₁ = blkOf r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ hbeq
      have hdiv : r₁.val / L = r₂.val / L := congrArg Fin.val hbeq
      have hp₁ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hr₁).2
      have hp₂ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hr₂).2
      have hlt2 : (blockFiber M L p n A a (r₁.val / L)).length < 2 := of_decide_eq_true hp₁.2
      have hm₁ : r₁ ∈ blockFiber M L p n A a (r₁.val / L) :=
        (mem_blockFiber_iff M L p n A a (r₁.val / L) r₁).mpr ⟨rfl, hp₁.1⟩
      have hm₂ : r₂ ∈ blockFiber M L p n A a (r₁.val / L) :=
        (mem_blockFiber_iff M L p n A a (r₁.val / L) r₂).mpr ⟨hdiv.symm, hp₂.1⟩
      -- A Nodup list of length < 2 containing both `r₁` and `r₂` forces `r₁ = r₂`!
      have hnd := blockFiber_nodup M L p n A a (r₁.val / L)
      cases hf : blockFiber M L p n A a (r₁.val / L) with
      | nil => rw [hf] at hm₁; cases hm₁
      | cons u t =>
        rw [hf] at hlt2 hm₁ hm₂
        cases t with
        | nil =>
          rcases List.mem_singleton.mp hm₁ with rfl
          rcases List.mem_singleton.mp hm₂ with rfl
          rfl
        | cons _ _ => simp only [List.length_cons] at hlt2; omega
    -- Injectivity on Nodup list `unpR` into `Fin (numBlocks M L)` implies `unpR.length ≤ numBlocks M L`!
    have hnd_unp : unpR.Nodup := (List.nodup_finRange M).filter _
    have hnd_map : (unpR.map blkOf).Nodup := by
      have aux : ∀ l : List (Fin M), l.Nodup → (∀ x, x ∈ l → x ∈ unpR) → (l.map blkOf).Nodup := by
        intro l
        induction l with
        | nil => intros; exact List.nodup_nil
        | cons x t ih =>
          intro hnd hsub
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd).2 (fun y hy => hsub y (List.mem_cons_of_mem _ hy))⟩
          rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
          have heq := hinj_unp y x (hsub y (List.mem_cons_of_mem _ hy)) (hsub x (List.mem_cons_self ..)) hyx
          exact (List.nodup_cons.mp hnd).1 (heq ▸ hy)
      exact aux unpR hnd_unp (fun _ h => h)
    have hlen_le : ∀ (l₁ l₂ : List (Fin (numBlocks M L))), l₁.Nodup → (∀ z, z ∈ l₁ → z ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intros; exact Nat.zero_le _
      | cons x t ih =>
        intro l₂ hnd hs
        have hx : x ∈ l₂ := hs x (List.mem_cons_self ..)
        have hxt : x ∉ t := (List.nodup_cons.mp hnd).1
        have ht : t.Nodup := (List.nodup_cons.mp hnd).2
        have hs' : ∀ z, z ∈ t → z ∈ l₂.erase x := fun z hz =>
          (List.mem_erase_of_ne (fun h => hxt (by subst h; exact hz))).mpr (hs z (List.mem_cons_of_mem _ hz))
        have hih := ih (l₂.erase x) ht hs'
        have her : (l₂.erase x).length + 1 = l₂.length := by
          rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
        simp only [List.length_cons]; omega
    have hfin := hlen_le (unpR.map blkOf) (List.finRange (numBlocks M L)) hnd_map (fun z _ => List.mem_finRange z)
    simpa only [List.length_map, List.length_finRange] using hfin
  have htot := length_flatMap_le (allExps p n) _ (numBlocks M L) (fun a _ => hper_a a)
  rw [allExps_length p n, Nat.mul_comm] at htot
  exact htot

/-! ### 4. Constructive Injective Coding of Intra-Block Distinct Pairs into `Fin (M * (L - 1))` -/

/-- Encode an intra-block distinct pair `(r, s)` (`r.val / L = s.val / L`, `s ≠ r`)
    into `Fin (M * (L - 1))` (for `2 ≤ L`). -/
def edgeCode {M L : Nat} (hL : 2 ≤ L) (r s : Fin M) : Fin (M * (L - 1)) :=
  let off : Nat := if s.val % L < r.val % L then s.val % L else s.val % L - 1
  ⟨r.val * (L - 1) + off, by
    have hL1 : 0 < L - 1 := by omega
    have hoff : off < L - 1 := by
      dsimp only [off]
      have hs : s.val % L < L := Nat.mod_lt _ (by omega)
      have hr : r.val % L < L := Nat.mod_lt _ (by omega)
      split <;> omega
    have hrm : r.val + 1 ≤ M := r.isLt
    calc r.val * (L - 1) + off
        < r.val * (L - 1) + (L - 1) := Nat.add_lt_add_left hoff _
      _ = (r.val + 1) * (L - 1) := by rw [Nat.succ_mul]
      _ ≤ M * (L - 1) := Nat.mul_le_mul_right (L - 1) hrm⟩

theorem edgeCode_eq_iff {M L : Nat} (hL : 2 ≤ L) {r₁ s₁ r₂ s₂ : Fin M}
    (hb₁ : s₁.val / L = r₁.val / L) (hne₁ : s₁ ≠ r₁)
    (hb₂ : s₂.val / L = r₂.val / L) (hne₂ : s₂ ≠ r₂) :
    edgeCode hL r₁ s₁ = edgeCode hL r₂ s₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by
  constructor
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only [edgeCode] at hval
    have hL1 : 0 < L - 1 := by omega
    have hoff₁ : (if s₁.val % L < r₁.val % L then s₁.val % L else s₁.val % L - 1) < L - 1 := by
      have hs := Nat.mod_lt s₁.val (by omega : 0 < L)
      have hr := Nat.mod_lt r₁.val (by omega : 0 < L)
      split <;> omega
    have hoff₂ : (if s₂.val % L < r₂.val % L then s₂.val % L else s₂.val % L - 1) < L - 1 := by
      have hs := Nat.mod_lt s₂.val (by omega : 0 < L)
      have hr := Nat.mod_lt r₂.val (by omega : 0 < L)
      split <;> omega
    -- Recover `r₁ = r₂` via integer division by `L - 1`!
    have hr_val : r₁.val = r₂.val := by
      have hdiv := congrArg (fun z => z / (L - 1)) hval
      rw [Nat.add_comm (r₁.val * _), Nat.add_mul_div_right _ _ hL1, Nat.div_eq_of_lt hoff₁, Nat.zero_add,
          Nat.add_comm (r₂.val * _), Nat.add_mul_div_right _ _ hL1, Nat.div_eq_of_lt hoff₂, Nat.zero_add] at hdiv
      exact hdiv
    have hr_eq : r₁ = r₂ := Fin.ext hr_val
    subst hr_eq
    -- Recover `s₁.val % L = s₂.val % L`!
    have hmod_ne₁ : s₁.val % L ≠ r₁.val % L := by
      intro hmeq
      apply hne₁; apply Fin.ext
      have h1 := (Nat.div_add_mod s₁.val L).symm
      have h2 := (Nat.div_add_mod r₁.val L).symm
      rw [hb₁, hmeq] at h1; omega
    have hmod_ne₂ : s₂.val % L ≠ r₁.val % L := by
      intro hmeq
      apply hne₂; apply Fin.ext
      have h1 := (Nat.div_add_mod s₂.val L).symm
      have h2 := (Nat.div_add_mod r₁.val L).symm
      rw [hb₂, hmeq] at h1; omega
    have hoff_eq : (if s₁.val % L < r₁.val % L then s₁.val % L else s₁.val % L - 1) =
                   (if s₂.val % L < r₁.val % L then s₂.val % L else s₂.val % L - 1) := by omega
    have hmod_eq : s₁.val % L = s₂.val % L := by
      by_cases h1 : s₁.val % L < r₁.val % L <;> by_cases h2 : s₂.val % L < r₁.val % L
      · simp only [h1, h2, ↓reduceIte] at hoff_eq; exact hoff_eq
      · simp only [h1, h2, ↓reduceIte] at hoff_eq; omega
      · simp only [h1, h2, ↓reduceIte] at hoff_eq; omega
      · simp only [h1, h2, ↓reduceIte] at hoff_eq; omega
    have hs_eq : s₁ = s₂ := by
      apply Fin.ext
      have h1 := (Nat.div_add_mod s₁.val L).symm
      have h2 := (Nat.div_add_mod s₂.val L).symm
      rw [hb₁, ← hb₂, hmod_eq] at h1; omega
    exact ⟨rfl, hs_eq⟩
  · intro ⟨hr, hs⟩; subst hr; subst hs; rfl

/-- Left inverse of `edgeCode` recovering `(r.val, s.val)` from `e : Fin (M * (L - 1))`. -/
def decodeEdgeVal (L : Nat) (eVal : Nat) : Nat × Nat :=
  let rVal := eVal / (L - 1)
  let off := eVal % (L - 1)
  let sMod := if off < rVal % L then off else off + 1
  (rVal, (rVal / L) * L + sMod)

theorem decodeEdgeVal_edgeCode {M L : Nat} (hL : 2 ≤ L) {r s : Fin M}
    (hb : s.val / L = r.val / L) (hne : s ≠ r) :
    decodeEdgeVal L (edgeCode hL r s).val = (r.val, s.val) := by
  have hL1 : 0 < L - 1 := by omega
  let off : Nat := if s.val % L < r.val % L then s.val % L else s.val % L - 1
  have hoff : off < L - 1 := by
    dsimp only [off]
    have hs := Nat.mod_lt s.val (by omega : 0 < L)
    have hr := Nat.mod_lt r.val (by omega : 0 < L)
    split <;> omega
  have hr_div : (edgeCode hL r s).val / (L - 1) = r.val := by
    show (r.val * (L - 1) + off) / (L - 1) = r.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL1, Nat.div_eq_of_lt hoff, Nat.zero_add]
  have hoff_mod : (edgeCode hL r s).val % (L - 1) = off := by
    show (r.val * (L - 1) + off) % (L - 1) = off
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  have hmod_ne : s.val % L ≠ r.val % L := by
    intro hmeq
    apply hne; apply Fin.ext
    have h1 := (Nat.div_add_mod s.val L).symm
    have h2 := (Nat.div_add_mod r.val L).symm
    rw [hb, hmeq] at h1; omega
  have hsMod : (if off < r.val % L then off else off + 1) = s.val % L := by
    dsimp only [off]
    by_cases hlt : s.val % L < r.val % L
    · simp [hlt]
    · have hgt : r.val % L < s.val % L := by omega
      have hge : ¬(s.val % L - 1 < r.val % L) := by omega
      simp only [hlt, hge, ↓reduceIte]
      omega
  unfold decodeEdgeVal
  dsimp only
  rw [hr_div, hoff_mod, hsMod]
  have hs_eq : (r.val / L) * L + s.val % L = s.val := by
    rw [← hb, Nat.mul_comm]; exact Nat.div_add_mod s.val L
  rw [hs_eq]

end CosetDerangementZ6.BlockDerangement
