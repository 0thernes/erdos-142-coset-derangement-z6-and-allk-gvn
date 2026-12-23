/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.
Zero-Mathlib Lean 4.36.0 prime-field linear algebra, Tao's diagonal slice-rank
lemma over `𝔽_p`, and asymmetric monomial-degree decomposition of linear-equation
indicators over `𝔽_p^n`.
-/

namespace CosetDerangementZ6.FpSliceRank

/-! ### 1. Prime-Field Arithmetic on `Fin p` -/

/-- Primality predicate for `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem isPrime_3 : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hmod : 3 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  match d with
  | 1 => exact Or.inl rfl
  | 3 => exact Or.inr rfl
  | 0 | 2 => simp at hmod
  | _ + 4 => omega

theorem isPrime_5 : IsPrime 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hmod : 5 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  match d with
  | 1 => exact Or.inl rfl
  | 5 => exact Or.inr rfl
  | 0 | 2 | 3 | 4 => simp at hmod
  | _ + 6 => omega

theorem isPrime_7 : IsPrime 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hmod : 7 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  match d with
  | 1 => exact Or.inl rfl
  | 7 => exact Or.inr rfl
  | 0 | 2 | 3 | 4 | 5 | 6 => simp at hmod
  | _ + 8 => omega

/-- Field operations on `Fin p` (requires `0 < p`). -/
def fpZero (p : Nat) (h : 0 < p) : Fin p := ⟨0, h⟩
def fpOne (p : Nat) (h : 1 < p) : Fin p := ⟨1, h⟩

def fpAdd {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpMul {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpNeg {p : Nat} (a : Fin p) : Fin p :=
  ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpSub {p : Nat} (a b : Fin p) : Fin p := fpAdd a (fpNeg b)

def fpPow {p : Nat} (h1 : 1 < p) (a : Fin p) : Nat → Fin p
  | 0     => fpOne p h1
  | k + 1 => fpMul a (fpPow h1 a k)

theorem fpAdd_comm {p : Nat} (a b : Fin p) : fpAdd a b = fpAdd b a := by
  apply Fin.ext; simp [fpAdd, Nat.add_comm]

theorem fpAdd_assoc {p : Nat} (a b c : Fin p) : fpAdd (fpAdd a b) c = fpAdd a (fpAdd b c) := by
  apply Fin.ext
  show ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fpAdd_zero {p : Nat} (h : 0 < p) (a : Fin p) : fpAdd a (fpZero p h) = a := by
  apply Fin.ext; simp [fpAdd, fpZero, Nat.mod_eq_of_lt a.isLt]

theorem fpZero_add {p : Nat} (h : 0 < p) (a : Fin p) : fpAdd (fpZero p h) a = a := by
  rw [fpAdd_comm, fpAdd_zero]

theorem fpAdd_neg {p : Nat} (h : 0 < p) (a : Fin p) : fpAdd a (fpNeg a) = fpZero p h := by
  apply Fin.ext
  show (a.val + (p - a.val) % p) % p = 0
  rw [Nat.add_mod_mod]
  have hle : a.val ≤ p := Nat.le_of_lt a.isLt
  rw [Nat.add_sub_cancel' hle, Nat.mod_self]

theorem fpSub_self {p : Nat} (h : 0 < p) (a : Fin p) : fpSub a a = fpZero p h :=
  fpAdd_neg h a

theorem fpMul_comm {p : Nat} (a b : Fin p) : fpMul a b = fpMul b a := by
  apply Fin.ext; simp [fpMul, Nat.mul_comm]

theorem fpMul_assoc {p : Nat} (a b c : Fin p) : fpMul (fpMul a b) c = fpMul a (fpMul b c) := by
  apply Fin.ext
  show ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fpMul_zero {p : Nat} (h : 0 < p) (a : Fin p) : fpMul a (fpZero p h) = fpZero p h := by
  apply Fin.ext; simp [fpMul, fpZero]

theorem fpZero_mul {p : Nat} (h : 0 < p) (a : Fin p) : fpMul (fpZero p h) a = fpZero p h := by
  rw [fpMul_comm, fpMul_zero]

theorem fpMul_one {p : Nat} (h1 : 1 < p) (a : Fin p) : fpMul a (fpOne p h1) = a := by
  apply Fin.ext; simp [fpMul, fpOne, Nat.mod_eq_of_lt a.isLt]

theorem fpOne_mul {p : Nat} (h1 : 1 < p) (a : Fin p) : fpMul (fpOne p h1) a = a := by
  rw [fpMul_comm, fpMul_one]

theorem fpMul_add {p : Nat} (a b c : Fin p) :
    fpMul a (fpAdd b c) = fpAdd (fpMul a b) (fpMul a c) := by
  apply Fin.ext
  show (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
  rw [Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod]

theorem fpAdd_mul {p : Nat} (a b c : Fin p) :
    fpMul (fpAdd a b) c = fpAdd (fpMul a c) (fpMul b c) := by
  rw [fpMul_comm, fpMul_add, fpMul_comm c a, fpMul_comm c b]

theorem fpMul_neg {p : Nat} (a b : Fin p) : fpMul a (fpNeg b) = fpNeg (fpMul a b) := by
  have hpos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have h1 : fpAdd (fpMul a b) (fpMul a (fpNeg b)) = fpZero p hpos := by
    rw [← fpMul_add, fpAdd_neg hpos, fpMul_zero]
  have h2 := congrArg (fpAdd (fpNeg (fpMul a b))) h1
  rw [← fpAdd_assoc, fpAdd_comm (fpNeg _), fpAdd_neg hpos, fpZero_add, fpAdd_zero] at h2
  exact h2

theorem fpNeg_mul {p : Nat} (a b : Fin p) : fpMul (fpNeg a) b = fpNeg (fpMul a b) := by
  rw [fpMul_comm, fpMul_neg, fpMul_comm]

theorem fpNeg_neg {p : Nat} (a : Fin p) : fpNeg (fpNeg a) = a := by
  have hpos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have h1 : fpAdd (fpNeg a) a = fpZero p hpos := by rw [fpAdd_comm, fpAdd_neg]
  have h2 := congrArg (fpAdd (fpNeg (fpNeg a))) h1
  rw [← fpAdd_assoc, fpAdd_comm (fpNeg (fpNeg a)), fpAdd_neg hpos, fpZero_add, fpAdd_zero] at h2
  exact h2.symm

theorem fpPow_add {p : Nat} (h1 : 1 < p) (a : Fin p) (m n : Nat) :
    fpPow h1 a (m + n) = fpMul (fpPow h1 a m) (fpPow h1 a n) := by
  induction m with
  | zero => simp [fpPow, fpOne_mul]
  | succ m ih =>
    rw [Nat.succ_add, fpPow, ih, fpPow, fpMul_assoc]

/-- Euclid's lemma for `IsPrime p`: if `p ∣ a * b`, then `p ∣ a` or `p ∣ b`. -/
theorem isPrime_dvd_mul {p : Nat} (hp : IsPrime p) {a b : Nat} (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgcd := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  rcases hgcd with h1 | hp_eq
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

/-- Integral domain property of `Fin p` for prime `p`. -/
theorem fpMul_ne_zero {p : Nat} (hp : IsPrime p) {a b : Fin p}
    (ha : a.val ≠ 0) (hb : b.val ≠ 0) : (fpMul a b).val ≠ 0 := by
  intro h0
  have hdvd : p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero h0
  rcases isPrime_dvd_mul hp hdvd with hpa | hpb
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hpa; omega
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hpb; omega

theorem fpMul_eq_zero_iff {p : Nat} (hp : IsPrime p) (a b : Fin p) :
    (fpMul a b).val = 0 ↔ a.val = 0 ∨ b.val = 0 := by
  constructor
  · intro h0
    by_cases ha : a.val = 0
    · exact Or.inl ha
    · by_cases hb : b.val = 0
      · exact Or.inr hb
      · exact absurd h0 (fpMul_ne_zero hp ha hb)
  · intro h
    rcases h with ha | hb
    · show (a.val * b.val) % p = 0; rw [ha, Nat.zero_mul, Nat.zero_mod]
    · show (a.val * b.val) % p = 0; rw [hb, Nat.mul_zero, Nat.zero_mod]

/-- Constructive multiplicative inverse in `𝔽_p` via `Fin p` search (zero `Classical.choice`!). -/
def fpInvSearch (p : Nat) (hpos : 0 < p) (a : Fin p) : Nat → Fin p
  | 0     => fpZero p hpos
  | k + 1 =>
      if hlt : k < p then
        let b : Fin p := ⟨k, hlt⟩
        if (fpMul a b).val = 1 then b else fpInvSearch p hpos a k
      else fpInvSearch p hpos a k

def fpInv {p : Nat} (hp : IsPrime p) (a : Fin p) : Fin p :=
  fpInvSearch p (isPrime_pos hp) a p

/-- Helper: in a `Nodup` list, `l.get i = l.get j → i = j`. -/
theorem list_nodup_get_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Fin l.length}
    (h : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        change a = t.get j' at h
        exact (List.nodup_cons.mp hnd).1 (h ▸ List.get_mem t j')
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        change t.get i' = a at h
        exact (List.nodup_cons.mp hnd).1 (h.symm ▸ List.get_mem t i')
      | succ j' =>
        exact congrArg Fin.succ (ih (List.nodup_cons.mp hnd).2 h)

/-- Pigeonhole on `Fin`: an injective function `f : Fin n → Fin n` is surjective. -/
theorem fin_surj_of_inj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ x y, f x = f y → x = y) : ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  have hnodup : ((List.finRange n).map f).Nodup := by
    have aux : ∀ l : List (Fin n), l.Nodup → (l.map f).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih (List.nodup_cons.mp hnd).2⟩
        rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
        exact (List.nodup_cons.mp hnd).1 (hinj b a hfb ▸ hb)
    exact aux (List.finRange n) (List.nodup_finRange n)
  intro y
  by_cases hmem : y ∈ (List.finRange n).map f
  · rcases List.mem_map.mp hmem with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · exfalso
    have hsub : ∀ z, z ∈ (y :: (List.finRange n).map f) → z ∈ List.finRange n :=
      fun z _ => List.mem_finRange z
    have hnd2 : (y :: (List.finRange n).map f).Nodup :=
      List.nodup_cons.mpr ⟨hmem, hnodup⟩
    have hlen_le : ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → (∀ z, z ∈ l₁ → z ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intros; exact Nat.zero_le _
      | cons a t ih =>
        intro l₂ hnd hs
        have ha : a ∈ l₂ := hs a (List.mem_cons_self ..)
        have hat : a ∉ t := (List.nodup_cons.mp hnd).1
        have ht : t.Nodup := (List.nodup_cons.mp hnd).2
        have hsub' : ∀ z, z ∈ t → z ∈ l₂.erase a := by
          intro z hz
          have hne : z ≠ a := fun heq => hat (heq ▸ hz)
          exact (List.mem_erase_of_ne hne).mpr (hs z (List.mem_cons_of_mem _ hz))
        have hih := ih (l₂.erase a) ht hsub'
        have her : (l₂.erase a).length + 1 = l₂.length := by
          rw [List.length_erase_of_mem ha]
          have hpos : 0 < l₂.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]
        omega
    have hle := hlen_le (y :: (List.finRange n).map f) (List.finRange n) hnd2 hsub
    simp only [List.length_cons, List.length_map, List.length_finRange] at hle
    omega

theorem fpMul_left_cancel {p : Nat} (hp : IsPrime p) {a x y : Fin p}
    (ha : a.val ≠ 0) (h : fpMul a x = fpMul a y) : x = y := by
  have hpos := isPrime_pos hp
  have h0 : fpMul a (fpSub x y) = fpZero p hpos := by
    unfold fpSub
    rw [fpMul_add, fpMul_neg, h, fpAdd_neg]
  have hz : (fpMul a (fpSub x y)).val = 0 := congrArg Fin.val h0
  rcases (fpMul_eq_zero_iff hp a (fpSub x y)).mp hz with ha0 | hxy0
  · exact absurd ha0 ha
  · have hsub0 : fpSub x y = fpZero p hpos := Fin.ext hxy0
    have hadd := congrArg (fun z => fpAdd z y) hsub0
    unfold fpSub at hadd
    rw [fpAdd_assoc, fpAdd_comm (fpNeg y) y, fpAdd_neg hpos, fpAdd_zero, fpZero_add] at hadd
    exact hadd

theorem fpMul_fpInv {p : Nat} (hp : IsPrime p) {a : Fin p} (ha : a.val ≠ 0) :
    fpMul a (fpInv hp a) = fpOne p (by have := hp.1; omega) := by
  have h1 : 1 < p := by have := hp.1; omega
  have hpos := isPrime_pos hp
  have hex : ∃ b : Fin p, (fpMul a b).val = 1 := by
    rcases fin_surj_of_inj (fun x => fpMul a x) (fun x y h => fpMul_left_cancel hp ha h) (fpOne p h1) with ⟨b, hb⟩
    exact ⟨b, congrArg Fin.val hb⟩
  have haux : ∀ k : Nat, (∃ b : Fin p, b.val < k ∧ (fpMul a b).val = 1) →
      (fpMul a (fpInvSearch p hpos a k)).val = 1 := by
    intro k
    induction k with
    | zero => intro ⟨b, hb, _⟩; omega
    | succ k ih =>
      intro ⟨b, hbk, hba⟩
      unfold fpInvSearch
      by_cases hlt : k < p
      · simp only [hlt, ↓reduceDIte]
        by_cases heq : (fpMul a ⟨k, hlt⟩).val = 1
        · rw [ite_eq_left_iff.mpr (fun hn => absurd heq hn)]
          exact heq
        · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
          apply ih
          refine ⟨b, ?_, hba⟩
          by_cases hbk' : b.val = k
          · exfalso
            have hbf : b = ⟨k, hlt⟩ := Fin.ext hbk'
            rw [hbf] at hba
            exact heq hba
          · omega
      · simp only [hlt, ↓reduceDIte]
        apply ih
        refine ⟨b, ?_, hba⟩
        have := b.isLt; omega
  apply Fin.ext
  exact haux p (let ⟨b, hb⟩ := hex; ⟨b, b.isLt, hb⟩)

/-! ### 2. Finite Sums over `Fin N` valued in `𝔽_p` -/

/-- Exact sum `∑_{i : Fin N} f i` in `𝔽_p`. -/
def sumFp {p : Nat} (hpos : 0 < p) (N : Nat) (f : Fin N → Fin p) : Fin p :=
  (List.finRange N).foldr (fun i acc => fpAdd (f i) acc) (fpZero p hpos)

theorem foldr_fpAdd_congr {p : Nat} {α : Type} (hpos : 0 < p) (l : List α)
    (f g : α → Fin p) (h : ∀ x, x ∈ l → f x = g x) :
    l.foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos) =
    l.foldr (fun x acc => fpAdd (g x) acc) (fpZero p hpos) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sumFp_congr {p : Nat} (hpos : 0 < p) {N : Nat} {f g : Fin N → Fin p}
    (h : ∀ i, f i = g i) : sumFp hpos N f = sumFp hpos N g :=
  foldr_fpAdd_congr hpos (List.finRange N) f g (fun i _ => h i)

theorem foldr_fpAdd_zero {p : Nat} {α : Type} (hpos : 0 < p) (l : List α) :
    l.foldr (fun _ acc => fpAdd (fpZero p hpos) acc) (fpZero p hpos) = fpZero p hpos := by
  induction l with
  | nil => rfl
  | cons _ t ih => rw [List.foldr_cons, ih, fpZero_add]

theorem sumFp_zero {p : Nat} (hpos : 0 < p) (N : Nat) :
    sumFp hpos N (fun _ => fpZero p hpos) = fpZero p hpos :=
  foldr_fpAdd_zero hpos (List.finRange N)

theorem foldr_fpAdd_add {p : Nat} {α : Type} (hpos : 0 < p) (l : List α) (f g : α → Fin p) :
    l.foldr (fun x acc => fpAdd (fpAdd (f x) (g x)) acc) (fpZero p hpos) =
    fpAdd (l.foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos))
          (l.foldr (fun x acc => fpAdd (g x) acc) (fpZero p hpos)) := by
  induction l with
  | nil => simp [fpAdd_zero]
  | cons a t ih =>
    simp only [List.foldr_cons, ih]
    rw [fpAdd_assoc, fpAdd_assoc, fpAdd_comm (g a), fpAdd_assoc, fpAdd_comm _ (g a)]

theorem sumFp_add {p : Nat} (hpos : 0 < p) (N : Nat) (f g : Fin N → Fin p) :
    sumFp hpos N (fun i => fpAdd (f i) (g i)) = fpAdd (sumFp hpos N f) (sumFp hpos N g) :=
  foldr_fpAdd_add hpos (List.finRange N) f g

theorem foldr_fpAdd_mul_left {p : Nat} {α : Type} (hpos : 0 < p) (c : Fin p)
    (l : List α) (f : α → Fin p) :
    l.foldr (fun x acc => fpAdd (fpMul c (f x)) acc) (fpZero p hpos) =
    fpMul c (l.foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos)) := by
  induction l with
  | nil => simp [fpMul_zero]
  | cons a t ih => simp only [List.foldr_cons, ih, fpMul_add]

theorem sumFp_mul_left {p : Nat} (hpos : 0 < p) (N : Nat) (c : Fin p) (f : Fin N → Fin p) :
    sumFp hpos N (fun i => fpMul c (f i)) = fpMul c (sumFp hpos N f) :=
  foldr_fpAdd_mul_left hpos c (List.finRange N) f

theorem sumFp_mul_right {p : Nat} (hpos : 0 < p) (N : Nat) (f : Fin N → Fin p) (c : Fin p) :
    sumFp hpos N (fun i => fpMul (f i) c) = fpMul (sumFp hpos N f) c := by
  rw [sumFp_congr hpos (fun i => fpMul_comm (f i) c), sumFp_mul_left, fpMul_comm]

theorem foldr_fpAdd_comm {p : Nat} {α β : Type} (hpos : 0 < p)
    (l₁ : List α) (l₂ : List β) (f : α → β → Fin p) :
    l₁.foldr (fun a acc => fpAdd (l₂.foldr (fun b acc' => fpAdd (f a b) acc') (fpZero p hpos)) acc) (fpZero p hpos) =
    l₂.foldr (fun b acc' => fpAdd (l₁.foldr (fun a acc => fpAdd (f a b) acc) (fpZero p hpos)) acc') (fpZero p hpos) := by
  induction l₁ with
  | nil => simp [foldr_fpAdd_zero]
  | cons a t ih =>
    simp only [List.foldr_cons, ih, ← foldr_fpAdd_add]

theorem sumFp_comm {p : Nat} (hpos : 0 < p) {M N : Nat} (f : Fin M → Fin N → Fin p) :
    sumFp hpos M (fun i => sumFp hpos N (fun j => f i j)) =
    sumFp hpos N (fun j => sumFp hpos M (fun i => f i j)) :=
  foldr_fpAdd_comm hpos (List.finRange M) (List.finRange N) f

theorem foldr_fpAdd_kronecker {p : Nat} {α : Type} [DecidableEq α] (hpos : 0 < p)
    (l : List α) (hnd : l.Nodup) (x₀ : α) (hx₀ : x₀ ∈ l) (c : Fin p) :
    l.foldr (fun x acc => fpAdd (if x = x₀ then c else fpZero p hpos) acc) (fpZero p hpos) = c := by
  induction l with
  | nil => cases hx₀
  | cons a t ih =>
    simp only [List.foldr_cons]
    by_cases ha : a = x₀
    · subst ha
      have hna : a ∉ t := (List.nodup_cons.mp hnd).1
      have hzero : t.foldr (fun x acc => fpAdd (if x = a then c else fpZero p hpos) acc) (fpZero p hpos) =
                   fpZero p hpos := by
        rw [foldr_fpAdd_congr hpos t _ (fun _ => fpZero p hpos) (fun x hx => by
          have hne : x ≠ a := fun h => hna (h ▸ hx)
          simp [hne])]
        exact foldr_fpAdd_zero hpos t
      simp only [↓reduceIte, hzero, fpAdd_zero]
    · simp only [ha, ↓reduceIte, fpZero_add]
      rcases List.mem_cons.mp hx₀ with rfl | hmt
      · exact absurd rfl ha
      · exact ih (List.nodup_cons.mp hnd).2 hmt

theorem sumFp_kronecker {p : Nat} (hpos : 0 < p) {N : Nat} (x₀ : Fin N) (c : Fin p) :
    sumFp hpos N (fun x => if x = x₀ then c else fpZero p hpos) = c :=
  foldr_fpAdd_kronecker hpos (List.finRange N) (List.nodup_finRange N) x₀ (List.mem_finRange x₀) c

theorem foldr_fpAdd_append {p : Nat} {α : Type} (hpos : 0 < p) (l₁ l₂ : List α) (f : α → Fin p) :
    (l₁ ++ l₂).foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos) =
    fpAdd (l₁.foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos))
          (l₂.foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos)) := by
  induction l₁ with
  | nil => simp [fpZero_add]
  | cons a t ih => simp only [List.cons_append, List.foldr_cons, ih, fpAdd_assoc]

theorem sumFp_succ {p : Nat} (hpos : 0 < p) (N : Nat) (f : Fin (N + 1) → Fin p) :
    sumFp hpos (N + 1) f = fpAdd (f ⟨0, Nat.succ_pos N⟩) (sumFp hpos N (fun i => f i.succ)) := by
  unfold sumFp
  rw [List.finRange_succ, List.foldr_cons]
  have aux : ∀ l : List (Fin N),
      (l.map Fin.succ).foldr (fun i acc => fpAdd (f i) acc) (fpZero p hpos) =
      l.foldr (fun i acc => fpAdd (f i.succ) acc) (fpZero p hpos) := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, ih]
  rw [aux]; rfl

theorem sumFp_bij {p : Nat} (hpos : 0 < p) {M N : Nat}
    (e : Fin M → Fin N) (inv : Fin N → Fin M)
    (he : ∀ i, inv (e i) = i) (hi : ∀ j, e (inv j) = j)
    (f : Fin N → Fin p) :
    sumFp hpos M (fun i => f (e i)) = sumFp hpos N f := by
  have h1 : ∀ i : Fin M, f (e i) = sumFp hpos N (fun j => if j = e i then f j else fpZero p hpos) := by
    intro i
    have hpt : ∀ j : Fin N, (if j = e i then f j else fpZero p hpos) =
                            (if j = e i then f (e i) else fpZero p hpos) := by
      intro j
      by_cases hje : j = e i
      · subst hje; simp
      · simp [hje]
    rw [sumFp_congr hpos hpt]
    exact (sumFp_kronecker hpos (e i) (f (e i))).symm
  rw [sumFp_congr hpos h1, sumFp_comm]
  apply sumFp_congr hpos; intro j
  have h2 : ∀ i : Fin M, (if j = e i then f j else fpZero p hpos) =
      (if i = inv j then f j else fpZero p hpos) := by
    intro i
    by_cases hij : i = inv j
    · subst hij; rw [hi j]; simp
    · have hne : j ≠ e i := fun h => hij (by rw [h, he i])
      simp [hij, hne]
  rw [sumFp_congr hpos h2]
  exact sumFp_kronecker hpos (inv j) (f j)

/-! ### 3. Constructive Homogeneous Linear System Lemma Over `𝔽_p` -/

/-- Skip index `j₀ : Fin (N + 1)` cleanly (zero Mathlib replacement for `Fin.succAbove`). -/
def finSkip {N : Nat} (j₀ : Fin (N + 1)) (k : Fin N) : Fin (N + 1) :=
  if _ : k.val < j₀.val then ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self N)⟩
  else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

theorem sumFp_punch_out {p : Nat} (hpos : 0 < p) (N : Nat) (j₀ : Fin (N + 1)) (f : Fin (N + 1) → Fin p) :
    sumFp hpos (N + 1) f =
    fpAdd (f j₀) (sumFp hpos N (fun k => f (finSkip j₀ k))) := by
  let e : Fin (N + 1) → Fin (N + 1) := fun idx =>
    match idx with
    | ⟨0, _⟩ => j₀
    | ⟨k + 1, hk⟩ => finSkip j₀ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  let inv : Fin (N + 1) → Fin (N + 1) := fun x =>
    if _ : x.val = j₀.val then ⟨0, Nat.succ_pos N⟩
    else if _ : x.val < j₀.val then ⟨x.val + 1, by have := j₀.isLt; omega⟩
    else ⟨x.val, x.isLt⟩
  have he : ∀ idx : Fin (N + 1), inv (e idx) = idx := by
    intro ⟨idx, hidx⟩
    cases idx with
    | zero =>
      change inv j₀ = ⟨0, Nat.succ_pos N⟩
      dsimp only [inv]; simp
    | succ k =>
      apply Fin.ext
      change (inv (finSkip j₀ ⟨k, Nat.lt_of_succ_lt_succ hidx⟩)).val = k + 1
      dsimp only [finSkip, inv]
      by_cases hlt : k < j₀.val
      · have hne : ¬(k = j₀.val) := by omega
        simp [hlt, hne]
      · have hne : ¬(k + 1 = j₀.val) := by omega
        have hnl : ¬(k + 1 < j₀.val) := by omega
        simp [hlt, hne, hnl]
  have hi : ∀ x : Fin (N + 1), e (inv x) = x := by
    intro ⟨xv, hxv⟩
    apply Fin.ext
    dsimp only [inv]
    by_cases hx : xv = j₀.val
    · simp only [hx, ↓reduceDIte]; change j₀.val = j₀.val; rfl
    · by_cases hlt : xv < j₀.val
      · simp only [hx, hlt, ↓reduceDIte]
        change (finSkip j₀ ⟨xv, _⟩).val = xv
        dsimp only [finSkip]; simp [hlt]
      · simp only [hx, hlt, ↓reduceDIte]
        cases xv with
        | zero => exfalso; omega
        | succ k =>
          change (finSkip j₀ ⟨k, _⟩).val = k + 1
          dsimp only [finSkip]
          have hnl : ¬(k < j₀.val) := by omega
          simp [hnl]
  rw [← sumFp_bij hpos e inv he hi f, sumFp_succ]
  rfl

/-- **Constructive Homogeneous Linear System Lemma Over `𝔽_p`**:
    If `m < N`, every system of `m` homogeneous linear equations in `N` unknowns over `𝔽_p`
    has a nonzero solution `v : Fin N → Fin p`. (Zero matrices, zero `Classical.choice`!) -/
theorem fp_homogeneous_nontrivial_sol {p : Nat} (hp : IsPrime p) :
    ∀ (m N : Nat), m < N →
      ∀ (A : Fin m → Fin N → Fin p),
        ∃ v : Fin N → Fin p,
          (∃ j : Fin N, (v j).val ≠ 0) ∧
          (∀ i : Fin m, sumFp (isPrime_pos hp) N (fun j => fpMul (A i j) (v j)) = fpZero p (isPrime_pos hp)) := by
  have hpos := isPrime_pos hp
  have h1 : 1 < p := by have := hp.1; omega
  intro m
  induction m with
  | zero =>
    intro N hN A
    refine ⟨fun j => if j.val = 0 then fpOne p h1 else fpZero p hpos, ?_, fun i => Fin.elim0 i⟩
    refine ⟨⟨0, hN⟩, ?_⟩
    simp [fpOne]
  | succ m ih =>
    intro N hN A
    have hrow0 : (∃ j₀ : Fin N, (A ⟨0, Nat.succ_pos m⟩ j₀).val ≠ 0) ∨
                 (∀ j : Fin N, A ⟨0, Nat.succ_pos m⟩ j = fpZero p hpos) := by
      have aux : ∀ k : Nat, k ≤ N →
          (∃ j₀ : Fin N, j₀.val < k ∧ (A ⟨0, Nat.succ_pos m⟩ j₀).val ≠ 0) ∨
          (∀ j : Fin N, j.val < k → A ⟨0, Nat.succ_pos m⟩ j = fpZero p hpos) := by
        intro k
        induction k with
        | zero => intro _; exact Or.inr (fun j hj => by omega)
        | succ k ihk =>
          intro hk
          by_cases hcur : (A ⟨0, Nat.succ_pos m⟩ ⟨k, hk⟩).val ≠ 0
          · exact Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hcur⟩
          · rcases ihk (by omega) with hfound | hall
            · rcases hfound with ⟨j₀, hj₀, hnz⟩
              exact Or.inl ⟨j₀, by omega, hnz⟩
            · refine Or.inr (fun j hj => ?_)
              by_cases hjk : j.val = k
              · apply Fin.ext
                have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
                rw [hjeq]; simp only [fpZero]; omega
              · exact hall j (by omega)
      rcases aux N (Nat.le_refl N) with ⟨j₀, _, hnz⟩ | hall
      · exact Or.inl ⟨j₀, hnz⟩
      · exact Or.inr (fun j => hall j j.isLt)
    rcases hrow0 with ⟨j₀, hj₀_nz⟩ | hall_zero
    · cases N with
      | zero => omega
      | succ N' =>
        let a00 := A ⟨0, Nat.succ_pos m⟩ j₀
        let inv00 := fpInv hp a00
        have hinv : fpMul a00 inv00 = fpOne p h1 := fpMul_fpInv hp hj₀_nz
        let A' : Fin m → Fin N' → Fin p := fun i k =>
          let j := finSkip j₀ k
          fpSub (A i.succ j) (fpMul (fpMul (A i.succ j₀) inv00) (A ⟨0, Nat.succ_pos m⟩ j))
        rcases ih N' (by omega) A' with ⟨w, ⟨k₀, hk₀_nz⟩, hw_sol⟩
        let vj0 : Fin p := fpNeg (fpMul inv00 (sumFp hpos N' (fun k => fpMul (A ⟨0, Nat.succ_pos m⟩ (finSkip j₀ k)) (w k))))
        let v : Fin (N' + 1) → Fin p := fun j =>
          if _ : j.val = j₀.val then vj0
          else if _ : j.val < j₀.val then w ⟨j.val, by have := j₀.isLt; omega⟩
          else w ⟨j.val - 1, by have := j.isLt; omega⟩
        have hv_j0 : v j₀ = vj0 := by simp [v]
        have hv_above : ∀ k : Fin N', v (finSkip j₀ k) = w k := by
          intro k
          dsimp only [v, finSkip]
          by_cases hlt : k.val < j₀.val
          · have hne : ¬(k.val = j₀.val) := by omega
            simp [hlt, hne]
          · have hne : ¬(k.val + 1 = j₀.val) := by omega
            have hnl : ¬(k.val + 1 < j₀.val) := by omega
            simp [hlt, hne, hnl]
        refine ⟨v, ⟨finSkip j₀ k₀, by rw [hv_above]; exact hk₀_nz⟩, fun i => ?_⟩
        rw [sumFp_punch_out hpos N' j₀]
        rw [hv_j0, sumFp_congr hpos (fun k => by rw [hv_above k])]
        cases i using Fin.cases with
        | zero =>
          change fpAdd (fpMul a00 vj0) (sumFp hpos N' (fun k => fpMul (A ⟨0, Nat.succ_pos m⟩ (finSkip j₀ k)) (w k))) = fpZero p hpos
          dsimp only [vj0]
          rw [fpMul_neg, ← fpMul_assoc, hinv, fpOne_mul, fpAdd_comm, fpAdd_neg]
        | succ i' =>
          have hi' := hw_sol i'
          dsimp only [A'] at hi'
          have hexp : ∀ k : Fin N',
              fpMul (fpSub (A i'.succ (finSkip j₀ k))
                           (fpMul (fpMul (A i'.succ j₀) inv00) (A ⟨0, Nat.succ_pos m⟩ (finSkip j₀ k)))) (w k) =
              fpAdd (fpMul (A i'.succ (finSkip j₀ k)) (w k))
                    (fpNeg (fpMul (fpMul (A i'.succ j₀) inv00) (fpMul (A ⟨0, Nat.succ_pos m⟩ (finSkip j₀ k)) (w k)))) := by
            intro k
            unfold fpSub
            rw [fpAdd_mul, fpNeg_mul, fpMul_assoc]
          rw [sumFp_congr hpos hexp, sumFp_add] at hi'
          have hneg_sum : sumFp hpos N' (fun k => fpNeg (fpMul (fpMul (A i'.succ j₀) inv00) (fpMul (A ⟨0, Nat.succ_pos m⟩ (finSkip j₀ k)) (w k)))) =
                          fpMul (A i'.succ j₀) vj0 := by
            dsimp only [vj0]
            rw [fpMul_neg, ← fpMul_assoc, ← sumFp_mul_left]
            have hneg_in : ∀ (l : List (Fin N')) (g : Fin N' → Fin p),
                l.foldr (fun k acc => fpAdd (fpNeg (g k)) acc) (fpZero p hpos) =
                fpNeg (l.foldr (fun k acc => fpAdd (g k) acc) (fpZero p hpos)) := by
              intro l g
              induction l with
              | nil => apply Fin.ext; simp [fpNeg, fpZero]
              | cons a t iht =>
                simp only [List.foldr_cons, iht]
                have hadd0 : fpAdd (fpAdd (g a) (t.foldr (fun k acc => fpAdd (g k) acc) (fpZero p hpos)))
                                   (fpAdd (fpNeg (g a)) (fpNeg (t.foldr (fun k acc => fpAdd (g k) acc) (fpZero p hpos)))) = fpZero p hpos := by
                  rw [fpAdd_assoc, ← fpAdd_assoc _ (fpNeg (g a)), fpAdd_comm _ (fpNeg (g a)),
                      ← fpAdd_assoc, ← fpAdd_assoc (g a) (fpNeg (g a)), fpAdd_neg hpos, fpZero_add, fpAdd_neg hpos]
                have hadd1 := congrArg (fpAdd (fpNeg (fpAdd (g a) (t.foldr (fun k acc => fpAdd (g k) acc) (fpZero p hpos))))) hadd0
                rw [← fpAdd_assoc, fpAdd_comm (fpNeg _), fpAdd_neg hpos, fpZero_add, fpAdd_zero] at hadd1
                exact hadd1
            exact hneg_in (List.finRange N') _
          rw [hneg_sum, fpAdd_comm] at hi'
          exact hi'
    · rcases ih N (by omega) (fun i => A i.succ) with ⟨v, hnz, hv⟩
      refine ⟨v, hnz, fun i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        rw [sumFp_congr hpos (fun j => by
          have hz : A 0 j = fpZero p hpos := hall_zero j
          rw [hz, fpZero_mul])]
        exact sumFp_zero hpos N
      | succ i' => exact hv i'

/-! ### 4. Tao's Diagonal Slice-Rank Lemma Over `𝔽_p` -/

/-- Support list of a vector `v : Fin N → Fin p`. -/
def suppList {p N : Nat} (v : Fin N → Fin p) : List (Fin N) :=
  (List.finRange N).filter (fun j => decide ((v j).val ≠ 0))

theorem mem_suppList_iff {p N : Nat} (v : Fin N → Fin p) (j : Fin N) :
    j ∈ suppList v ↔ (v j).val ≠ 0 := by
  simp [suppList]

theorem suppList_nodup {p N : Nat} (v : Fin N → Fin p) : (suppList v).Nodup :=
  (List.nodup_finRange N).filter _

theorem suppList_length_le {p N : Nat} (v : Fin N → Fin p) : (suppList v).length ≤ N := by
  unfold suppList
  have h := List.length_filter_le (fun j => decide ((v j).val ≠ 0)) (List.finRange N)
  simpa only [List.length_finRange] using h

/-- Constructive maximum-support kernel vector: given `r₁` homogeneous equations on `Fin N`,
    there exists a vector `v` in their kernel with `N ≤ r₁ + (suppList v).length`! -/
theorem fp_kernel_large_support {p : Nat} (hp : IsPrime p) (r₁ N : Nat)
    (F : Fin r₁ → Fin N → Fin p) :
    ∃ v : Fin N → Fin p,
      (∀ a : Fin r₁, sumFp (isPrime_pos hp) N (fun x => fpMul (F a x) (v x)) = fpZero p (isPrime_pos hp)) ∧
      N ≤ r₁ + (suppList v).length := by
  have hpos := isPrime_pos hp
  have step : ∀ v : Fin N → Fin p,
      (∀ a : Fin r₁, sumFp hpos N (fun x => fpMul (F a x) (v x)) = fpZero p hpos) →
      r₁ + (suppList v).length < N →
      ∃ v' : Fin N → Fin p,
        (∀ a : Fin r₁, sumFp hpos N (fun x => fpMul (F a x) (v' x)) = fpZero p hpos) ∧
        (suppList v).length < (suppList v').length := by
    intro v hv hlt
    let supp := suppList v
    let s := supp.length
    have h1 : 1 < p := by have := hp.1; omega
    let A : Fin (r₁ + s) → Fin N → Fin p := fun i x =>
      if hi : i.val < r₁ then F ⟨i.val, hi⟩ x
      else
        let idx : Fin s := ⟨i.val - r₁, by omega⟩
        if x = supp.get idx then fpOne p h1 else fpZero p hpos
    rcases fp_homogeneous_nontrivial_sol hp (r₁ + s) N hlt A with ⟨w, ⟨j₀, hj₀_nz⟩, hw⟩
    have hw_ker : ∀ a : Fin r₁, sumFp hpos N (fun x => fpMul (F a x) (w x)) = fpZero p hpos := by
      intro a
      have ha := hw ⟨a.val, by omega⟩
      dsimp only [A] at ha
      simp only [a.isLt, ↓reduceDIte] at ha
      exact ha
    have hw_disj : ∀ x : Fin N, (v x).val ≠ 0 → w x = fpZero p hpos := by
      intro x hx
      have hmem : x ∈ supp := (mem_suppList_iff v x).mpr hx
      rcases List.mem_iff_get.mp hmem with ⟨idx, hidx⟩
      have hi := hw ⟨r₁ + idx.val, by omega⟩
      dsimp only [A] at hi
      have hnot : ¬(r₁ + idx.val < r₁) := by omega
      simp only [hnot, ↓reduceDIte] at hi
      have hidx_eq : (⟨r₁ + idx.val - r₁, by omega⟩ : Fin s) = idx := by apply Fin.ext; simp
      rw [hidx_eq, hidx] at hi
      have hpt : ∀ y : Fin N,
          fpMul (if y = x then fpOne p h1 else fpZero p hpos) (w y) =
          if y = x then w x else fpZero p hpos := by
        intro y
        by_cases hyx : y = x
        · subst hyx; simp [fpOne_mul]
        · simp [hyx, fpZero_mul]
      rw [sumFp_congr hpos hpt, sumFp_kronecker] at hi
      exact hi
    let v' : Fin N → Fin p := fun x => fpAdd (v x) (w x)
    refine ⟨v', ?_, ?_⟩
    · intro a
      rw [sumFp_congr hpos (fun x => fpMul_add (F a x) (v x) (w x)), sumFp_add, hv a, hw_ker a, fpAdd_zero]
    · have hsub : ∀ x, x ∈ suppList v → x ∈ suppList v' := by
        intro x hx
        have hvx : (v x).val ≠ 0 := (mem_suppList_iff v x).mp hx
        have hwx : w x = fpZero p hpos := hw_disj x hvx
        rw [mem_suppList_iff]
        dsimp only [v']
        rw [hwx, fpAdd_zero]
        exact hvx
      have hj0_not : j₀ ∉ suppList v := by
        intro hmem
        have hwx := hw_disj j₀ ((mem_suppList_iff v j₀).mp hmem)
        exact hj₀_nz (congrArg Fin.val hwx)
      have hj0_in : j₀ ∈ suppList v' := by
        rw [mem_suppList_iff]
        have hvj0 : v j₀ = fpZero p hpos := by
          apply Fin.ext
          by_cases h : (v j₀).val = 0
          · exact h
          · exact absurd ((mem_suppList_iff v j₀).mpr h) hj0_not
        dsimp only [v']
        rw [hvj0, fpZero_add]
        exact hj₀_nz
      have hlen_le : ∀ (l₁ l₂ : List (Fin N)), l₁.Nodup → (∀ z, z ∈ l₁ → z ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁
        induction l₁ with
        | nil => intros; exact Nat.zero_le _
        | cons a t ih =>
          intro l₂ hnd hs
          have ha : a ∈ l₂ := hs a (List.mem_cons_self ..)
          have hat : a ∉ t := (List.nodup_cons.mp hnd).1
          have ht : t.Nodup := (List.nodup_cons.mp hnd).2
          have hsub' : ∀ z, z ∈ t → z ∈ l₂.erase a := fun z hz =>
            (List.mem_erase_of_ne (fun heq => hat (by subst heq; exact hz))).mpr (hs z (List.mem_cons_of_mem _ hz))
          have hih := ih (l₂.erase a) ht hsub'
          have her : (l₂.erase a).length + 1 = l₂.length := by
            rw [List.length_erase_of_mem ha]
            have := List.length_pos_of_mem ha; omega
          simp only [List.length_cons]; omega
      have hnd2 : (j₀ :: suppList v).Nodup := List.nodup_cons.mpr ⟨hj0_not, suppList_nodup v⟩
      have hs2 : ∀ z, z ∈ j₀ :: suppList v → z ∈ suppList v' := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact hj0_in
        · exact hsub z hzt
      have hle := hlen_le (j₀ :: suppList v) (suppList v') hnd2 hs2
      simp only [List.length_cons] at hle
      omega
  have loop : ∀ fuel : Nat, ∀ v : Fin N → Fin p,
      N - (suppList v).length ≤ fuel →
      (∀ a : Fin r₁, sumFp hpos N (fun x => fpMul (F a x) (v x)) = fpZero p hpos) →
      ∃ v' : Fin N → Fin p,
        (∀ a : Fin r₁, sumFp hpos N (fun x => fpMul (F a x) (v' x)) = fpZero p hpos) ∧
        N ≤ r₁ + (suppList v').length := by
    intro fuel
    induction fuel with
    | zero =>
      intro v hfuel hv
      refine ⟨v, hv, ?_⟩
      omega
    | succ fuel ih =>
      intro v hfuel hv
      by_cases hdone : N ≤ r₁ + (suppList v).length
      · exact ⟨v, hv, hdone⟩
      · rcases step v hv (by omega) with ⟨v', hv', hinc⟩
        exact ih v' (by have := suppList_length_le v'; omega) hv'
  exact loop N (fun _ => fpZero p hpos) (Nat.sub_le _ _) (fun a => by
    rw [sumFp_congr hpos (fun x => fpMul_zero hpos (F a x))]
    exact sumFp_zero hpos N)

/-- **TAO'S DIAGONAL SLICE-RANK LEMMA OVER EVERY PRIME FIELD `𝔽_p`**:
    If `T : Fin N → Fin N → Fin N → Fin p` is diagonal-nonzero and admits a slice-rank
    decomposition with `r₁ + r₂ + r₃` slices, then `N ≤ r₁ + r₂ + r₃`!
    Completely constructive — zero `Classical.choice`, zero Mathlib! -/
theorem diag_srank_ge_card {p : Nat} (hp : IsPrime p) (N r₁ r₂ r₃ : Nat)
    (T : Fin N → Fin N → Fin N → Fin p)
    (hdiag : ∀ x : Fin N, (T x x x).val ≠ 0)
    (hoff : ∀ x y z : Fin N, (T x y z).val ≠ 0 → x = y ∧ y = z)
    (f₁ : Fin r₁ → Fin N → Fin p) (g₁ : Fin r₁ → Fin N → Fin N → Fin p)
    (f₂ : Fin r₂ → Fin N → Fin p) (g₂ : Fin r₂ → Fin N → Fin N → Fin p)
    (f₃ : Fin r₃ → Fin N → Fin p) (g₃ : Fin r₃ → Fin N → Fin N → Fin p)
    (hdecomp : ∀ x y z : Fin N,
      T x y z =
        fpAdd (sumFp (isPrime_pos hp) r₁ (fun a => fpMul (f₁ a x) (g₁ a y z)))
              (fpAdd (sumFp (isPrime_pos hp) r₂ (fun b => fpMul (f₂ b y) (g₂ b x z)))
                     (sumFp (isPrime_pos hp) r₃ (fun c => fpMul (f₃ c z) (g₃ c x y))))) :
    N ≤ r₁ + r₂ + r₃ := by
  have hpos := isPrime_pos hp
  rcases fp_kernel_large_support hp r₁ N f₁ with ⟨v, hv_ker, hv_supp⟩
  by_cases hle : N ≤ r₁ + r₂ + r₃
  · exact hle
  · exfalso
    let supp := suppList v
    let s := supp.length
    have hlt_s : r₂ + r₃ < s := by
      change r₂ + r₃ < (suppList v).length
      omega
    let W : Fin (r₂ + r₃) → Fin s → Fin p := fun idx k =>
      let z := supp.get k
      if hi : idx.val < r₂ then
        sumFp hpos N (fun x => fpMul (v x) (g₂ ⟨idx.val, hi⟩ x z))
      else
        f₃ ⟨idx.val - r₂, by have := idx.isLt; omega⟩ z
    rcases fp_homogeneous_nontrivial_sol hp (r₂ + r₃) s hlt_s W with ⟨u, ⟨k₀, hk₀_nz⟩, hu_sol⟩
    let y₀ : Fin N := supp.get k₀
    have hy0_nz : (v y₀).val ≠ 0 := (mem_suppList_iff v y₀).mp (List.get_mem supp k₀)
    have hM_diag : ∀ z : Fin N,
        sumFp hpos N (fun x => fpMul (v x) (T x y₀ z)) =
        if z = y₀ then fpMul (v y₀) (T y₀ y₀ y₀) else fpZero p hpos := by
      intro z
      by_cases hzy : z = y₀
      · rw [hzy]
        simp only [↓reduceIte]
        have hpt : ∀ x : Fin N,
            fpMul (v x) (T x y₀ y₀) = if x = y₀ then fpMul (v y₀) (T y₀ y₀ y₀) else fpZero p hpos := by
          intro x
          by_cases hxy : x = y₀
          · rw [hxy]; simp
          · simp only [hxy, ↓reduceIte]
            have hT0 : T x y₀ y₀ = fpZero p hpos := by
              apply Fin.ext
              by_cases hz0 : (T x y₀ y₀).val = 0
              · exact hz0
              · exact absurd (hoff x y₀ y₀ hz0).1 hxy
            rw [hT0, fpMul_zero]
        rw [sumFp_congr hpos hpt, sumFp_kronecker]
      · simp only [hzy, ↓reduceIte]
        have hpt : ∀ x : Fin N, fpMul (v x) (T x y₀ z) = fpZero p hpos := by
          intro x
          have hT0 : T x y₀ z = fpZero p hpos := by
            apply Fin.ext
            by_cases hz0 : (T x y₀ z).val = 0
            · exact hz0
            · exact absurd (hoff x y₀ z hz0).2 (fun h => hzy h.symm)
          rw [hT0, fpMul_zero]
        rw [sumFp_congr hpos hpt, sumFp_zero]
    have hlhs : sumFp hpos s (fun k => fpMul (sumFp hpos N (fun x => fpMul (v x) (T x y₀ (supp.get k)))) (u k)) =
                fpMul (fpMul (v y₀) (T y₀ y₀ y₀)) (u k₀) := by
      have hpt : ∀ k : Fin s,
          fpMul (sumFp hpos N (fun x => fpMul (v x) (T x y₀ (supp.get k)))) (u k) =
          if k = k₀ then fpMul (fpMul (v y₀) (T y₀ y₀ y₀)) (u k₀) else fpZero p hpos := by
        intro k
        rw [hM_diag (supp.get k)]
        by_cases hkk0 : k = k₀
        · rw [hkk0]; simp [y₀]
        · have hne : supp.get k ≠ y₀ := fun heq => hkk0 (list_nodup_get_inj (suppList_nodup v) heq)
          simp only [hkk0, hne, ↓reduceIte, fpZero_mul]
      rw [sumFp_congr hpos hpt, sumFp_kronecker]
    have hM_slice : ∀ z : Fin N,
        sumFp hpos N (fun x => fpMul (v x) (T x y₀ z)) =
        fpAdd (sumFp hpos r₂ (fun b => fpMul (f₂ b y₀) (sumFp hpos N (fun x => fpMul (v x) (g₂ b x z)))))
              (sumFp hpos r₃ (fun c => fpMul (sumFp hpos N (fun x => fpMul (v x) (g₃ c x y₀))) (f₃ c z))) := by
      intro z
      rw [sumFp_congr hpos (fun x => by rw [hdecomp x y₀ z, fpMul_add, fpMul_add])]
      rw [sumFp_add, sumFp_add]
      have ht1 : sumFp hpos N (fun x => fpMul (v x) (sumFp hpos r₁ (fun a => fpMul (f₁ a x) (g₁ a y₀ z)))) =
                 fpZero p hpos := by
        rw [sumFp_congr hpos (fun x => by rw [← sumFp_mul_left])]
        rw [sumFp_comm]
        have ha0 : ∀ a : Fin r₁,
            sumFp hpos N (fun x => fpMul (v x) (fpMul (f₁ a x) (g₁ a y₀ z))) = fpZero p hpos := by
          intro a
          have hrew : ∀ x, fpMul (v x) (fpMul (f₁ a x) (g₁ a y₀ z)) =
                           fpMul (fpMul (f₁ a x) (v x)) (g₁ a y₀ z) := by
            intro x; rw [← fpMul_assoc, fpMul_comm (v x)]
          rw [sumFp_congr hpos hrew, sumFp_mul_right, hv_ker a, fpZero_mul]
        rw [sumFp_congr hpos ha0, sumFp_zero]
      have ht2 : sumFp hpos N (fun x => fpMul (v x) (sumFp hpos r₂ (fun b => fpMul (f₂ b y₀) (g₂ b x z)))) =
                 sumFp hpos r₂ (fun b => fpMul (f₂ b y₀) (sumFp hpos N (fun x => fpMul (v x) (g₂ b x z)))) := by
        rw [sumFp_congr hpos (fun x => by rw [← sumFp_mul_left])]
        rw [sumFp_comm]
        apply sumFp_congr hpos; intro b
        rw [← sumFp_mul_left]
        apply sumFp_congr hpos; intro x
        rw [← fpMul_assoc, fpMul_comm (v x), fpMul_assoc]
      have ht3 : sumFp hpos N (fun x => fpMul (v x) (sumFp hpos r₃ (fun c => fpMul (f₃ c z) (g₃ c x y₀)))) =
                 sumFp hpos r₃ (fun c => fpMul (sumFp hpos N (fun x => fpMul (v x) (g₃ c x y₀))) (f₃ c z)) := by
        rw [sumFp_congr hpos (fun x => by rw [← sumFp_mul_left])]
        rw [sumFp_comm]
        apply sumFp_congr hpos; intro c
        rw [← sumFp_mul_right]
        apply sumFp_congr hpos; intro x
        rw [fpMul_comm (f₃ c z), ← fpMul_assoc]
      rw [ht1, ht2, ht3, fpZero_add]
    have hrhs : sumFp hpos s (fun k => fpMul (sumFp hpos N (fun x => fpMul (v x) (T x y₀ (supp.get k)))) (u k)) =
                fpZero p hpos := by
      rw [sumFp_congr hpos (fun k => by rw [hM_slice (supp.get k), fpAdd_mul])]
      rw [sumFp_add]
      have hs2 : sumFp hpos s (fun k => fpMul (sumFp hpos r₂ (fun b => fpMul (f₂ b y₀) (sumFp hpos N (fun x => fpMul (v x) (g₂ b x (supp.get k)))))) (u k)) =
                 fpZero p hpos := by
        rw [sumFp_congr hpos (fun k => by rw [← sumFp_mul_right])]
        rw [sumFp_comm]
        have hb0 : ∀ b : Fin r₂,
            sumFp hpos s (fun k => fpMul (fpMul (f₂ b y₀) (sumFp hpos N (fun x => fpMul (v x) (g₂ b x (supp.get k))))) (u k)) =
            fpZero p hpos := by
          intro b
          rw [sumFp_congr hpos (fun k => fpMul_assoc _ _ _), sumFp_mul_left]
          have hsol := hu_sol ⟨b.val, by omega⟩
          dsimp only [W] at hsol
          simp only [b.isLt, ↓reduceDIte] at hsol
          rw [hsol, fpMul_zero]
        rw [sumFp_congr hpos hb0, sumFp_zero]
      have hs3 : sumFp hpos s (fun k => fpMul (sumFp hpos r₃ (fun c => fpMul (sumFp hpos N (fun x => fpMul (v x) (g₃ c x y₀))) (f₃ c (supp.get k)))) (u k)) =
                 fpZero p hpos := by
        rw [sumFp_congr hpos (fun k => by rw [← sumFp_mul_right])]
        rw [sumFp_comm]
        have hc0 : ∀ c : Fin r₃,
            sumFp hpos s (fun k => fpMul (fpMul (sumFp hpos N (fun x => fpMul (v x) (g₃ c x y₀))) (f₃ c (supp.get k))) (u k)) =
            fpZero p hpos := by
          intro c
          rw [sumFp_congr hpos (fun k => fpMul_assoc _ _ _), sumFp_mul_left]
          have hsol := hu_sol ⟨r₂ + c.val, by omega⟩
          dsimp only [W] at hsol
          have hnot : ¬(r₂ + c.val < r₂) := by omega
          simp only [hnot, ↓reduceDIte] at hsol
          have hceq : (⟨r₂ + c.val - r₂, by omega⟩ : Fin r₃) = c := by apply Fin.ext; simp
          rw [hceq] at hsol
          rw [hsol, fpMul_zero]
        rw [sumFp_congr hpos hc0, sumFp_zero]
      rw [hs2, hs3, fpAdd_zero]
    have h0 : fpMul (fpMul (v y₀) (T y₀ y₀ y₀)) (u k₀) = fpZero p hpos := by
      rw [← hlhs, hrhs]
    have hnz1 := fpMul_ne_zero hp hy0_nz (hdiag y₀)
    have hnz2 := fpMul_ne_zero hp hnz1 hk₀_nz
    exact hnz2 (congrArg Fin.val h0)

/-! ### 5. Fermat's Little Theorem & Single-Coordinate Polynomial Indicator -/

/-- Product of a list in `𝔽_p`. -/
def prodFp {p : Nat} (h1 : 1 < p) : List (Fin p) → Fin p
  | []     => fpOne p h1
  | a :: t => fpMul a (prodFp h1 t)

theorem prodFp_perm_eq {p : Nat} (h1 : 1 < p) {l₁ l₂ : List (Fin p)}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    prodFp h1 l₁ = prodFp h1 l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exfalso; exact absurd ((heq b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a t₁ ih =>
    have ha₂ : a ∈ l₂ := (heq a).mp (List.mem_cons_self ..)
    have hat₁ : a ∉ t₁ := (List.nodup_cons.mp hnd₁).1
    have ht₁ : t₁.Nodup := (List.nodup_cons.mp hnd₁).2
    have hsplit : ∀ (l : List (Fin p)), a ∈ l → prodFp h1 l = fpMul a (prodFp h1 (l.erase a)) := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons b tb iht =>
        intro hmem
        by_cases hba : b = a
        · subst hba; simp [prodFp]
        · have hm : a ∈ tb := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact absurd rfl hba
            · exact h
          have her : (b :: tb).erase a = b :: tb.erase a := List.erase_cons_tail (by simp [hba])
          rw [her, prodFp, prodFp, iht hm, ← fpMul_assoc, fpMul_comm b a, fpMul_assoc]
    rw [prodFp, hsplit l₂ ha₂]
    congr 1
    apply ih ht₁ (hnd₂.erase a)
    intro x
    by_cases hxa : x = a
    · subst hxa
      constructor
      · intro hx; exact absurd hx hat₁
      · intro hx; exact absurd hx (List.Nodup.not_mem_erase hnd₂)
    · rw [List.mem_erase_of_ne hxa]
      constructor
      · intro hx; exact (heq x).mp (List.mem_cons_of_mem _ hx)
      · intro hx
        rcases List.mem_cons.mp ((heq x).mpr hx) with rfl | ht
        · exact absurd rfl hxa
        · exact ht

theorem prodFp_map_mul {p : Nat} (h1 : 1 < p) (a : Fin p) (l : List (Fin p)) :
    prodFp h1 (l.map (fpMul a)) = fpMul (fpPow h1 a l.length) (prodFp h1 l) := by
  induction l with
  | nil => simp [prodFp, fpPow, fpOne_mul]
  | cons b t ih =>
    simp only [List.map_cons, List.length_cons, prodFp, fpPow, ih]
    rw [fpMul_assoc, ← fpMul_assoc b, fpMul_comm b (fpPow h1 a t.length), fpMul_assoc, fpMul_assoc]

theorem prodFp_ne_zero {p : Nat} (hp : IsPrime p) (l : List (Fin p))
    (h : ∀ x, x ∈ l → x.val ≠ 0) :
    (prodFp (by have := hp.1; omega) l).val ≠ 0 := by
  induction l with
  | nil => simp [prodFp, fpOne]
  | cons a t ih =>
    simp only [prodFp]
    exact fpMul_ne_zero hp (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- **Fermat's Little Theorem in `𝔽_p`**: for every prime `p` and nonzero `a : Fin p`,
    `fpPow h1 a (p - 1) = fpOne p h1`! -/
theorem fp_fermat_little {p : Nat} (hp : IsPrime p) {a : Fin p} (ha : a.val ≠ 0) :
    fpPow (by have := hp.1; omega) a (p - 1) = fpOne p (by have := hp.1; omega) := by
  have h1 : 1 < p := by have := hp.1; omega
  let nz : List (Fin p) := (List.finRange (p - 1)).map (fun i => ⟨i.val + 1, by omega⟩)
  have hlen : nz.length = p - 1 := by simp [nz]
  have hmem_nz : ∀ x : Fin p, x ∈ nz ↔ x.val ≠ 0 := by
    intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      simp
    · intro hnz
      have hxpos : 0 < x.val := Nat.pos_of_ne_zero hnz
      refine List.mem_map.mpr ⟨⟨x.val - 1, by have := x.isLt; omega⟩, List.mem_finRange _, ?_⟩
      apply Fin.ext; simp; omega
  have hnd_nz : nz.Nodup := by
    have aux : ∀ l : List (Fin (p - 1)), l.Nodup →
        (l.map (fun i : Fin (p - 1) => (⟨i.val + 1, by omega⟩ : Fin p))).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons b t ih =>
        intro hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd).2⟩
        rcases List.mem_map.mp hm with ⟨c, hc, hce⟩
        have hbc : c = b := Fin.ext (by have := congrArg Fin.val hce; dsimp at this; omega)
        exact (List.nodup_cons.mp hnd).1 (hbc ▸ hc)
    exact aux (List.finRange (p - 1)) (List.nodup_finRange (p - 1))
  have hnd_map : (nz.map (fpMul a)).Nodup := by
    have aux : ∀ l : List (Fin p), l.Nodup → (l.map (fpMul a)).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons b t ih =>
        intro hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd).2⟩
        rcases List.mem_map.mp hm with ⟨c, hc, hce⟩
        exact (List.nodup_cons.mp hnd).1 (fpMul_left_cancel hp ha hce ▸ hc)
    exact aux nz hnd_nz
  have hperm : ∀ x : Fin p, x ∈ nz.map (fpMul a) ↔ x ∈ nz := by
    intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact (hmem_nz _).mpr (fpMul_ne_zero hp ha ((hmem_nz y).mp hy))
    · intro hx
      have hxz : x.val ≠ 0 := (hmem_nz x).mp hx
      have hinv := fpMul_fpInv hp ha
      have hinv_nz : (fpInv hp a).val ≠ 0 := by
        intro h0
        have : fpMul a (fpInv hp a) = fpZero p (isPrime_pos hp) := by
          apply Fin.ext; show (a.val * (fpInv hp a).val) % p = 0; rw [h0, Nat.mul_zero, Nat.zero_mod]
        rw [this] at hinv
        have := congrArg Fin.val hinv
        simp [fpZero, fpOne] at this
      let y := fpMul (fpInv hp a) x
      have hy : y ∈ nz := (hmem_nz y).mpr (fpMul_ne_zero hp hinv_nz hxz)
      refine List.mem_map.mpr ⟨y, hy, ?_⟩
      dsimp only [y]
      rw [← fpMul_assoc, hinv, fpOne_mul]
  have heq : prodFp h1 (nz.map (fpMul a)) = prodFp h1 nz :=
    prodFp_perm_eq h1 hnd_map hnd_nz hperm
  rw [prodFp_map_mul, hlen] at heq
  have hp_nz : (prodFp h1 nz).val ≠ 0 :=
    prodFp_ne_zero hp nz (fun x hx => (hmem_nz x).mp hx)
  have heq2 : fpMul (prodFp h1 nz) (fpPow h1 a (p - 1)) = fpMul (prodFp h1 nz) (fpOne p h1) := by
    rw [fpMul_comm, heq, fpMul_one]
  exact fpMul_left_cancel hp hp_nz heq2

/-- Exact indicator `1 - u^{p-1}` in `𝔽_p`: equals `1` if `u = 0`, else `0`. -/
theorem fp_indicator_eq_one_sub_pow {p : Nat} (hp : IsPrime p) (u : Fin p) :
    fpSub (fpOne p (by have := hp.1; omega)) (fpPow (by have := hp.1; omega) u (p - 1)) =
    if u.val = 0 then fpOne p (by have := hp.1; omega) else fpZero p (isPrime_pos hp) := by
  have hpos := isPrime_pos hp
  have h1 : 1 < p := by have := hp.1; omega
  by_cases hu : u.val = 0
  · simp only [hu, ↓reduceIte]
    have hpm1 : 1 ≤ p - 1 := by have := hp.1; omega
    have hu0 : u = fpZero p hpos := Fin.ext hu
    have hpow0 : fpPow h1 u (p - 1) = fpZero p hpos := by
      cases hk : p - 1 with
      | zero => omega
      | succ k => rw [fpPow, hu0, fpZero_mul]
    rw [hpow0]
    apply Fin.ext; simp [fpSub, fpAdd, fpNeg, fpOne, fpZero, Nat.mod_eq_of_lt h1]
  · simp only [hu, ↓reduceIte]
    rw [fp_fermat_little hp hu, fpSub_self]

/-! ### 6. Trinomial Expansion & Asymmetric Monomial Decomposition Over `𝔽_p^n` -/

/-- Helper: evaluation of the Kronecker delta triple sum `i = j = l = 0` gives `1`. -/
theorem sumFp_triple_zero_delta {p : Nat} (hpos : 0 < p) (h1 : 1 < p) (x y z : Fin p) :
    sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
      fpMul (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then fpOne p h1 else fpZero p hpos)
            (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))))) =
    fpOne p h1 := by
  have hpt : ∀ i : Fin p,
      sumFp hpos p (fun j => sumFp hpos p (fun l =>
        fpMul (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then fpOne p h1 else fpZero p hpos)
              (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val))))) =
      if i = fpZero p hpos then fpOne p h1 else fpZero p hpos := by
    intro i
    by_cases hi : i = fpZero p hpos
    · rw [hi]; split
      · have hptj : ∀ j : Fin p,
            sumFp hpos p (fun l =>
              fpMul (if (fpZero p hpos).val = 0 ∧ j.val = 0 ∧ l.val = 0 then fpOne p h1 else fpZero p hpos)
                    (fpMul (fpPow h1 x (fpZero p hpos).val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))) =
            if j = fpZero p hpos then fpOne p h1 else fpZero p hpos := by
          intro j
          by_cases hj : j = fpZero p hpos
          · rw [hj]; split
            · have hptl : ∀ l : Fin p,
                  fpMul (if (fpZero p hpos).val = 0 ∧ (fpZero p hpos).val = 0 ∧ l.val = 0 then fpOne p h1 else fpZero p hpos)
                        (fpMul (fpPow h1 x (fpZero p hpos).val) (fpMul (fpPow h1 y (fpZero p hpos).val) (fpPow h1 z l.val))) =
                  if l = fpZero p hpos then fpOne p h1 else fpZero p hpos := by
                intro l
                by_cases hl : l = fpZero p hpos
                · rw [hl]; simp [fpZero, fpPow, fpMul_one]
                · have hlv : l.val ≠ 0 := fun h => hl (Fin.ext h)
                  simp [hl, hlv, fpZero_mul]
              rw [sumFp_congr hpos hptl, sumFp_kronecker]
            · contradiction
          · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
            split
            · contradiction
            · rw [sumFp_congr hpos (fun l => by
                split
                · rename_i hc; exact absurd hc.2.1 hjv
                · exact fpZero_mul hpos _), sumFp_zero]
        rw [sumFp_congr hpos hptj, sumFp_kronecker]
      · contradiction
    · have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      split
      · contradiction
      · rw [sumFp_congr hpos (fun j => by
          rw [sumFp_congr hpos (fun l => by
            split
            · rename_i hc; exact absurd hc.1 hiv
            · exact fpZero_mul hpos _), sumFp_zero]), sumFp_zero]
  rw [sumFp_congr hpos hpt, sumFp_kronecker]

/-- Exact trinomial power expansion `(x + c*y + z)^k` for `k < p` over `𝔽_p`. -/
theorem fpPow_trinomial_expand {p : Nat} (hp : IsPrime p) (c : Fin p) :
    ∀ k : Nat, k < p →
      ∃ coeff : Fin p → Fin p → Fin p → Fin p,
        (∀ i j l : Fin p, k < i.val + j.val + l.val → coeff i j l = fpZero p (isPrime_pos hp)) ∧
        ∀ x y z : Fin p,
          fpPow (by have := hp.1; omega) (fpAdd x (fpAdd (fpMul c y) z)) k =
          sumFp (isPrime_pos hp) p (fun i =>
            sumFp (isPrime_pos hp) p (fun j =>
              sumFp (isPrime_pos hp) p (fun l =>
                fpMul (coeff i j l)
                      (fpMul (fpPow (by have := hp.1; omega) x i.val)
                             (fpMul (fpPow (by have := hp.1; omega) y j.val)
                                    (fpPow (by have := hp.1; omega) z l.val)))))) := by
  have hpos := isPrime_pos hp
  have h1 : 1 < p := by have := hp.1; omega
  intro k
  induction k with
  | zero =>
    intro _
    let coeff : Fin p → Fin p → Fin p → Fin p := fun i j l =>
      if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then fpOne p h1 else fpZero p hpos
    refine ⟨coeff, fun i j l hgt => ?_, fun x y z => ?_⟩
    · dsimp only [coeff]
      have : ¬(i.val = 0 ∧ j.val = 0 ∧ l.val = 0) := by omega
      simp [this]
    · exact (sumFp_triple_zero_delta hpos h1 x y z).symm
  | succ k ih =>
    intro hkp
    rcases ih (by omega) with ⟨c₀, hc₀_deg, hc₀_eq⟩
    let cX : Fin p → Fin p → Fin p → Fin p := fun i j l =>
      if hi : 0 < i.val then c₀ ⟨i.val - 1, by have := i.isLt; omega⟩ j l else fpZero p hpos
    let cY : Fin p → Fin p → Fin p → Fin p := fun i j l =>
      if hj : 0 < j.val then fpMul c (c₀ i ⟨j.val - 1, by have := j.isLt; omega⟩ l) else fpZero p hpos
    let cZ : Fin p → Fin p → Fin p → Fin p := fun i j l =>
      if hl : 0 < l.val then c₀ i j ⟨l.val - 1, by have := l.isLt; omega⟩ else fpZero p hpos
    let coeff : Fin p → Fin p → Fin p → Fin p := fun i j l =>
      fpAdd (cX i j l) (fpAdd (cY i j l) (cZ i j l))
    refine ⟨coeff, fun i j l hgt => ?_, fun x y z => ?_⟩
    · dsimp only [coeff, cX, cY, cZ]
      have hx0 : (if hi : 0 < i.val then c₀ ⟨i.val - 1, by have := i.isLt; omega⟩ j l else fpZero p hpos) = fpZero p hpos := by
        split
        · apply hc₀_deg; dsimp; omega
        · rfl
      have hy0 : (if hj : 0 < j.val then fpMul c (c₀ i ⟨j.val - 1, by have := j.isLt; omega⟩ l) else fpZero p hpos) = fpZero p hpos := by
        split
        · rw [hc₀_deg _ _ _ (by dsimp; omega), fpMul_zero]
        · rfl
      have hz0 : (if hl : 0 < l.val then c₀ i j ⟨l.val - 1, by have := l.isLt; omega⟩ else fpZero p hpos) = fpZero p hpos := by
        split
        · apply hc₀_deg; dsimp; omega
        · rfl
      rw [hx0, hy0, hz0, fpAdd_zero, fpAdd_zero]
    · have hshift : ∀ (G : Fin p → Fin p) (u : Fin p),
          G ⟨p - 1, by omega⟩ = fpZero p hpos →
          fpMul u (sumFp hpos p (fun t => fpMul (G t) (fpPow h1 u t.val))) =
          sumFp hpos p (fun t => fpMul (if ht : 0 < t.val then G ⟨t.val - 1, by have := t.isLt; omega⟩ else fpZero p hpos) (fpPow h1 u t.val)) := by
        intro G u htop
        rw [← sumFp_mul_left]
        let rot : Fin p → Fin p := fun t => ⟨(t.val + 1) % p, Nat.mod_lt _ hpos⟩
        let unrot : Fin p → Fin p := fun t => ⟨(t.val + (p - 1)) % p, Nat.mod_lt _ hpos⟩
        have hru : ∀ t : Fin p, unrot (rot t) = t := by
          intro t; apply Fin.ext
          show ((t.val + 1) % p + (p - 1)) % p = t.val
          rw [Nat.mod_add_mod]
          have h1' : t.val + 1 + (p - 1) = t.val + p := by omega
          rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
        have hur : ∀ t : Fin p, rot (unrot t) = t := by
          intro t; apply Fin.ext
          show ((t.val + (p - 1)) % p + 1) % p = t.val
          rw [Nat.mod_add_mod]
          have h1' : t.val + (p - 1) + 1 = t.val + p := by omega
          rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
        rw [← sumFp_bij hpos rot unrot hru hur (fun t => fpMul (if ht : 0 < t.val then G ⟨t.val - 1, by have := t.isLt; omega⟩ else fpZero p hpos) (fpPow h1 u t.val))]
        apply sumFp_congr hpos; intro t
        by_cases htl : t.val + 1 < p
        · have hrot_val : (rot t).val = t.val + 1 := Nat.mod_eq_of_lt htl
          have hpos_r : 0 < (rot t).val := by omega
          split
          · have hsub : (⟨(rot t).val - 1, by have := (rot t).isLt; omega⟩ : Fin p) = t := by
              apply Fin.ext; dsimp; omega
            rw [hsub, hrot_val, fpPow, ← fpMul_assoc, fpMul_comm u (G t), fpMul_assoc]
          · contradiction
        · have ht_top : t = ⟨p - 1, by omega⟩ := by apply Fin.ext; dsimp; have := t.isLt; omega
          have hrot0 : (rot t).val = 0 := by
            show (t.val + 1) % p = 0
            have : t.val + 1 = p := by have := t.isLt; omega
            rw [this, Nat.mod_self]
          split
          · omega
          · rw [ht_top, htop, fpZero_mul, fpMul_zero, fpZero_mul]
      rw [fpPow, hc₀_eq x y z, fpAdd_mul, fpAdd_mul]
      have hrhs_split :
          sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
            fpMul (coeff i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))))) =
          fpAdd (sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
            fpMul (cX i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))))))
            (fpAdd (sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
              fpMul (cY i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))))))
              (sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
                fpMul (cZ i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))))))) := by
        simp only [coeff, fpAdd_mul, sumFp_add]
      rw [hrhs_split]
      have hswap_ijl : ∀ (F : Fin p → Fin p → Fin p → Fin p),
          sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l => F i j l))) =
          sumFp hpos p (fun j => sumFp hpos p (fun l => sumFp hpos p (fun i => F i j l))) := by
        intro F
        rw [sumFp_comm]
        exact sumFp_congr hpos (fun j => sumFp_comm hpos (fun i l => F i j l))
      have hX_eq :
          fpMul x (sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
            fpMul (c₀ i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val))))))) =
          sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
            fpMul (cX i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))))) := by
        rw [hswap_ijl, hswap_ijl (fun i j l => fpMul (cX i j l) _), ← sumFp_mul_left]
        apply sumFp_congr hpos; intro j
        rw [← sumFp_mul_left]
        apply sumFp_congr hpos; intro l
        let yz := fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)
        have hl1 : sumFp hpos p (fun i => fpMul (c₀ i j l) (fpMul (fpPow h1 x i.val) yz)) =
                   fpMul (sumFp hpos p (fun i => fpMul (c₀ i j l) (fpPow h1 x i.val))) yz := by
          rw [← sumFp_mul_right]
          exact sumFp_congr hpos (fun i => by rw [fpMul_assoc])
        have hr1 : sumFp hpos p (fun i => fpMul (cX i j l) (fpMul (fpPow h1 x i.val) yz)) =
                   fpMul (sumFp hpos p (fun i => fpMul (cX i j l) (fpPow h1 x i.val))) yz := by
          rw [← sumFp_mul_right]
          exact sumFp_congr hpos (fun i => by rw [fpMul_assoc])
        rw [hl1, hr1, ← fpMul_assoc]
        congr 1
        exact hshift (fun i => c₀ i j l) x (hc₀_deg ⟨p - 1, by omega⟩ j l (by dsimp; omega))
      have hY_eq :
          fpMul (fpMul c y) (sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
            fpMul (c₀ i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val))))))) =
          sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
            fpMul (cY i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))))) := by
        rw [← sumFp_mul_left]
        apply sumFp_congr hpos; intro i
        rw [sumFp_comm hpos, sumFp_comm hpos (fun j l => fpMul (cY i j l) _), ← sumFp_mul_left]
        apply sumFp_congr hpos; intro l
        let xz := fpMul (fpPow h1 x i.val) (fpPow h1 z l.val)
        have hl1 : sumFp hpos p (fun j => fpMul (c₀ i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))) =
                   fpMul (sumFp hpos p (fun j => fpMul (c₀ i j l) (fpPow h1 y j.val))) xz := by
          rw [← sumFp_mul_right]
          apply sumFp_congr hpos; intro j
          dsimp only [xz]
          rw [fpMul_assoc]
          congr 1
          rw [← fpMul_assoc, fpMul_comm (fpPow h1 x i.val) (fpPow h1 y j.val), fpMul_assoc]
        have hr1 : sumFp hpos p (fun j => fpMul (cY i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))) =
                   fpMul (sumFp hpos p (fun j => fpMul (cY i j l) (fpPow h1 y j.val))) xz := by
          rw [← sumFp_mul_right]
          apply sumFp_congr hpos; intro j
          dsimp only [xz]
          rw [fpMul_assoc]
          congr 1
          rw [← fpMul_assoc, fpMul_comm (fpPow h1 x i.val) (fpPow h1 y j.val), fpMul_assoc]
        rw [hl1, hr1, ← fpMul_assoc, fpMul_assoc c y]
        congr 1
        rw [hshift (fun j => c₀ i j l) y (hc₀_deg i ⟨p - 1, by omega⟩ l (by dsimp; omega)), ← sumFp_mul_left]
        apply sumFp_congr hpos; intro j
        dsimp only [cY]
        split
        · rw [fpMul_assoc]
        · rw [fpZero_mul, fpMul_zero]
      have hZ_eq :
          fpMul z (sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
            fpMul (c₀ i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val))))))) =
          sumFp hpos p (fun i => sumFp hpos p (fun j => sumFp hpos p (fun l =>
            fpMul (cZ i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))))) := by
        rw [← sumFp_mul_left]
        apply sumFp_congr hpos; intro i
        rw [← sumFp_mul_left]
        apply sumFp_congr hpos; intro j
        let xy := fpMul (fpPow h1 x i.val) (fpPow h1 y j.val)
        have hl1 : sumFp hpos p (fun l => fpMul (c₀ i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))) =
                   fpMul (sumFp hpos p (fun l => fpMul (c₀ i j l) (fpPow h1 z l.val))) xy := by
          rw [← sumFp_mul_right]
          apply sumFp_congr hpos; intro l
          dsimp only [xy]
          rw [← fpMul_assoc (fpPow h1 x i.val), fpMul_comm xy (fpPow h1 z l.val), fpMul_assoc]
        have hr1 : sumFp hpos p (fun l => fpMul (cZ i j l) (fpMul (fpPow h1 x i.val) (fpMul (fpPow h1 y j.val) (fpPow h1 z l.val)))) =
                   fpMul (sumFp hpos p (fun l => fpMul (cZ i j l) (fpPow h1 z l.val))) xy := by
          rw [← sumFp_mul_right]
          apply sumFp_congr hpos; intro l
          dsimp only [xy]
          rw [← fpMul_assoc (fpPow h1 x i.val), fpMul_comm xy (fpPow h1 z l.val), fpMul_assoc]
        rw [hl1, hr1, ← fpMul_assoc]
        congr 1
        exact hshift (fun l => c₀ i j l) z (hc₀_deg i j ⟨p - 1, by omega⟩ (by dsimp; omega))
      rw [hX_eq, hY_eq, hZ_eq]

/-- Single-coordinate indicator `1 - (x + c*y + z)^{p-1}` expanded as a degree `≤ p - 1` polynomial. -/
theorem fp_coord_indicator_expand {p : Nat} (hp : IsPrime p) (c : Fin p) :
    ∃ coeff : Fin p → Fin p → Fin p → Fin p,
      (∀ i j l : Fin p, p - 1 < i.val + j.val + l.val → coeff i j l = fpZero p (isPrime_pos hp)) ∧
      ∀ x y z : Fin p,
        (if (fpAdd x (fpAdd (fpMul c y) z)).val = 0 then fpOne p (by have := hp.1; omega)
         else fpZero p (isPrime_pos hp)) =
        sumFp (isPrime_pos hp) p (fun i =>
          sumFp (isPrime_pos hp) p (fun j =>
            sumFp (isPrime_pos hp) p (fun l =>
              fpMul (coeff i j l)
                    (fpMul (fpPow (by have := hp.1; omega) x i.val)
                           (fpMul (fpPow (by have := hp.1; omega) y j.val)
                                  (fpPow (by have := hp.1; omega) z l.val)))))) := by
  have hpos := isPrime_pos hp
  have h1 : 1 < p := by have := hp.1; omega
  rcases fpPow_trinomial_expand hp c (p - 1) (by omega) with ⟨c₀, hc₀_deg, hc₀_eq⟩
  let coeff : Fin p → Fin p → Fin p → Fin p := fun i j l =>
    if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then fpSub (fpOne p h1) (c₀ i j l)
    else fpNeg (c₀ i j l)
  refine ⟨coeff, fun i j l hgt => ?_, fun x y z => ?_⟩
  · dsimp only [coeff]
    have hnot : ¬(i.val = 0 ∧ j.val = 0 ∧ l.val = 0) := by omega
    simp only [hnot, ↓reduceIte, hc₀_deg i j l hgt]
    apply Fin.ext; simp [fpNeg, fpZero]
  · rw [← fp_indicator_eq_one_sub_pow hp (fpAdd x (fpAdd (fpMul c y) z)), hc₀_eq x y z]
    have hsplit : ∀ i j l : Fin p,
        coeff i j l = fpAdd (if i.val = 0 ∧ j.val = 0 ∧ l.val = 0 then fpOne p h1 else fpZero p hpos)
                            (fpNeg (c₀ i j l)) := by
      intro i j l; dsimp only [coeff]
      by_cases h0 : i.val = 0 ∧ j.val = 0 ∧ l.val = 0
      · simp [h0, fpSub]
      · simp [h0, fpZero_add]
    have hneg_sum : ∀ {N : Nat} (g : Fin N → Fin p),
        sumFp hpos N (fun i => fpNeg (g i)) = fpNeg (sumFp hpos N g) := by
      intro N g
      unfold sumFp
      have aux : ∀ l : List (Fin N),
          l.foldr (fun i acc => fpAdd (fpNeg (g i)) acc) (fpZero p hpos) =
          fpNeg (l.foldr (fun i acc => fpAdd (g i) acc) (fpZero p hpos)) := by
        intro l; induction l with
        | nil => apply Fin.ext; simp [fpNeg, fpZero]
        | cons a t ih =>
          simp only [List.foldr_cons, ih]
          have h0 : fpAdd (fpAdd (g a) (t.foldr (fun i acc => fpAdd (g i) acc) (fpZero p hpos)))
                          (fpAdd (fpNeg (g a)) (fpNeg (t.foldr (fun i acc => fpAdd (g i) acc) (fpZero p hpos)))) = fpZero p hpos := by
            rw [fpAdd_assoc, ← fpAdd_assoc _ (fpNeg (g a)), fpAdd_comm _ (fpNeg (g a)),
                ← fpAdd_assoc, ← fpAdd_assoc (g a) (fpNeg (g a)), fpAdd_neg hpos, fpZero_add, fpAdd_neg hpos]
          have h2 := congrArg (fpAdd (fpNeg (fpAdd (g a) (t.foldr (fun i acc => fpAdd (g i) acc) (fpZero p hpos))))) h0
          rw [← fpAdd_assoc, fpAdd_comm (fpNeg _), fpAdd_neg hpos, fpZero_add, fpAdd_zero] at h2
          exact h2
      exact aux (List.finRange N)
    simp only [hsplit, fpAdd_mul, sumFp_add, sumFp_triple_zero_delta hpos h1 x y z, fpNeg_mul, hneg_sum]
    rfl

/-! ### 7. Exponent Lists, `M_p(n, d)`, and Master Asymmetric Indicator Decomposition -/

/-- Monomial degree `∑_{t=0}^{n-1} e(t)` of an exponent vector `e : Fin n → Fin p`. -/
def monomDeg {p n : Nat} (e : Fin n → Fin p) : Nat :=
  ((List.finRange n).map (fun t => (e t).val)).sum

/-- Monomial evaluation `∏_{t=0}^{n-1} a(t)^{e(t)}` in `𝔽_p`. -/
def monomEval {p n : Nat} (h1 : 1 < p) (e a : Fin n → Fin p) : Fin p :=
  prodFp h1 ((List.finRange n).map (fun t => fpPow h1 (a t) (e t).val))

/-- Cons a coordinate `d : α` onto a vector `v : Fin n → α`. -/
def vecCons {α : Type} {n : Nat} (d : α) (v : Fin n → α) : Fin (n + 1) → α :=
  fun i => Fin.cases d v i

theorem vecCons_zero {α : Type} {n : Nat} (d : α) (v : Fin n → α) :
    vecCons d v ⟨0, Nat.succ_pos n⟩ = d := rfl

theorem vecCons_succ {α : Type} {n : Nat} (d : α) (v : Fin n → α) (i : Fin n) :
    vecCons d v i.succ = v i := rfl

theorem monomDeg_vecCons {p n : Nat} (d : Fin p) (e : Fin n → Fin p) :
    monomDeg (vecCons d e) = d.val + monomDeg e := by
  unfold monomDeg
  rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
  rfl

theorem monomEval_vecCons {p n : Nat} (h1 : 1 < p) (d : Fin p) (e : Fin n → Fin p)
    (a : Fin (n + 1) → Fin p) :
    monomEval h1 (vecCons d e) a =
    fpMul (fpPow h1 (a ⟨0, Nat.succ_pos n⟩) d.val) (monomEval h1 e (fun i => a i.succ)) := by
  unfold monomEval
  rw [List.finRange_succ, List.map_cons, prodFp, List.map_map]
  rfl

/-- Canonical list of all `p^n` exponent vectors `Fin n → Fin p`. -/
def allExps (p : Nat) : (n : Nat) → List (Fin n → Fin p)
  | 0     => [Fin.elim0]
  | n + 1 => (List.finRange p).flatMap (fun d => (allExps p n).map (vecCons d))

/-- Canonical list of exponent vectors of degree `≤ d`. -/
def monomsLe (p n d : Nat) : List (Fin n → Fin p) :=
  (allExps p n).filter (fun e => decide (monomDeg e ≤ d))

/-- Exact monomial count `M_p(n, d) = #{e ∈ {0,…,p-1}^n : ∑ e_i ≤ d}`. -/
def M_p (p n d : Nat) : Nat := (monomsLe p n d).length

theorem foldr_fpAdd_flatMap {p : Nat} {α β : Type} (hpos : 0 < p)
    (l : List α) (g : α → List β) (f : β → Fin p) :
    (l.flatMap g).foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos) =
    l.foldr (fun a acc => fpAdd ((g a).foldr (fun x acc' => fpAdd (f x) acc') (fpZero p hpos)) acc) (fpZero p hpos) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, foldr_fpAdd_append, List.foldr_cons, ih]

theorem foldr_fpAdd_map {p : Nat} {α β : Type} (hpos : 0 < p)
    (l : List α) (g : α → β) (f : β → Fin p) :
    (l.map g).foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos) =
    l.foldr (fun a acc => fpAdd (f (g a)) acc) (fpZero p hpos) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.foldr_cons, ih]

theorem foldr_fpAdd_filter {p : Nat} {α : Type} (hpos : 0 < p)
    (l : List α) (pred : α → Bool) (f : α → Fin p) :
    (l.filter pred).foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos) =
    l.foldr (fun x acc => fpAdd (if pred x then f x else fpZero p hpos) acc) (fpZero p hpos) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.foldr_cons]
    cases hpa : pred a
    · simp only [Bool.false_eq_true, ↓reduceIte, fpZero_add, ih]
    · simp only [↓reduceIte, List.foldr_cons, ih]

theorem foldr_fpAdd_get {p : Nat} {α : Type} (hpos : 0 < p) (l : List α) (f : α → Fin p) :
    sumFp hpos l.length (fun i => f (l.get i)) =
    l.foldr (fun x acc => fpAdd (f x) acc) (fpZero p hpos) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.length_cons, sumFp_succ, List.foldr_cons]
    rw [← ih]
    rfl

theorem foldr_fpAdd_mul_dist {p : Nat} {α β : Type} (hpos : 0 < p)
    (l₁ : List α) (l₂ : List β) (F : α → Fin p) (G : β → Fin p) :
    fpMul (l₁.foldr (fun a acc => fpAdd (F a) acc) (fpZero p hpos))
          (l₂.foldr (fun b acc => fpAdd (G b) acc) (fpZero p hpos)) =
    l₁.foldr (fun a acc => fpAdd (l₂.foldr (fun b acc' => fpAdd (fpMul (F a) (G b)) acc') (fpZero p hpos)) acc) (fpZero p hpos) := by
  induction l₁ with
  | nil => simp [fpZero_mul]
  | cons a t ih =>
    rw [List.foldr_cons, List.foldr_cons, fpAdd_mul, ih, ← foldr_fpAdd_mul_left]

/-- Exact multi-coordinate indicator `1[a₁ + c*a₂ + a₃ = 0]` on `(𝔽_p^n)^3`:
    expanded into monomials `a₁^{e₁} a₂^{e₂} a₃^{e₃}` of total degree `≤ (p - 1) * n`. -/
theorem fp_vec_indicator_poly_expand {p : Nat} (hp : IsPrime p) (c : Fin p) :
    ∀ n : Nat,
      ∃ C : (Fin n → Fin p) → (Fin n → Fin p) → (Fin n → Fin p) → Fin p,
        (∀ e₁ e₂ e₃ : Fin n → Fin p,
          (p - 1) * n < monomDeg e₁ + monomDeg e₂ + monomDeg e₃ →
          C e₁ e₂ e₃ = fpZero p (isPrime_pos hp)) ∧
        ∀ a₁ a₂ a₃ : Fin n → Fin p,
          (if (∀ t : Fin n, (fpAdd (a₁ t) (fpAdd (fpMul c (a₂ t)) (a₃ t))).val = 0)
           then fpOne p (by have := hp.1; omega) else fpZero p (isPrime_pos hp)) =
          (allExps p n).foldr (fun e₁ acc₁ =>
            fpAdd ((allExps p n).foldr (fun e₂ acc₂ =>
              fpAdd ((allExps p n).foldr (fun e₃ acc₃ =>
                fpAdd (fpMul (C e₁ e₂ e₃)
                             (fpMul (monomEval (by have := hp.1; omega) e₁ a₁)
                                    (fpMul (monomEval (by have := hp.1; omega) e₂ a₂)
                                           (monomEval (by have := hp.1; omega) e₃ a₃)))) acc₃) (fpZero p (isPrime_pos hp))) acc₂) (fpZero p (isPrime_pos hp))) acc₁) (fpZero p (isPrime_pos hp)) := by
  have hpos := isPrime_pos hp
  have h1 : 1 < p := by have := hp.1; omega
  rcases fp_coord_indicator_expand hp c with ⟨c₁, hc₁_deg, hc₁_eq⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => fpOne p h1, fun e₁ e₂ e₃ hgt => ?_, fun a₁ a₂ a₃ => ?_⟩
    · simp [monomDeg] at hgt
    · have hall : ∀ t : Fin 0, (fpAdd (a₁ t) (fpAdd (fpMul c (a₂ t)) (a₃ t))).val = 0 := fun t => Fin.elim0 t
      simp [hall, allExps, monomEval, prodFp, fpMul_one, fpAdd_zero]
  | succ n ih =>
    rcases ih with ⟨Cn, hCn_deg, hCn_eq⟩
    let C : (Fin (n + 1) → Fin p) → (Fin (n + 1) → Fin p) → (Fin (n + 1) → Fin p) → Fin p :=
      fun e₁ e₂ e₃ =>
        fpMul (c₁ (e₁ ⟨0, Nat.succ_pos n⟩) (e₂ ⟨0, Nat.succ_pos n⟩) (e₃ ⟨0, Nat.succ_pos n⟩))
              (Cn (fun t => e₁ t.succ) (fun t => e₂ t.succ) (fun t => e₃ t.succ))
    refine ⟨C, fun e₁ e₂ e₃ hgt => ?_, fun a₁ a₂ a₃ => ?_⟩
    · have hdeg_split : ∀ e : Fin (n + 1) → Fin p,
          monomDeg e = (e ⟨0, Nat.succ_pos n⟩).val + monomDeg (fun t => e t.succ) := by
        intro e; unfold monomDeg
        rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]; rfl
      rw [hdeg_split e₁, hdeg_split e₂, hdeg_split e₃, Nat.mul_succ] at hgt
      dsimp only [C]
      by_cases hhead : p - 1 < (e₁ ⟨0, Nat.succ_pos n⟩).val + (e₂ ⟨0, Nat.succ_pos n⟩).val + (e₃ ⟨0, Nat.succ_pos n⟩).val
      · rw [hc₁_deg _ _ _ hhead, fpZero_mul]
      · rw [hCn_deg _ _ _ (by omega), fpMul_zero]
    · have hprod_ind :
          (if (∀ t : Fin (n + 1), (fpAdd (a₁ t) (fpAdd (fpMul c (a₂ t)) (a₃ t))).val = 0)
           then fpOne p h1 else fpZero p hpos) =
          fpMul (if (fpAdd (a₁ ⟨0, Nat.succ_pos n⟩) (fpAdd (fpMul c (a₂ ⟨0, Nat.succ_pos n⟩)) (a₃ ⟨0, Nat.succ_pos n⟩))).val = 0
                 then fpOne p h1 else fpZero p hpos)
                (if (∀ t : Fin n, (fpAdd (a₁ t.succ) (fpAdd (fpMul c (a₂ t.succ)) (a₃ t.succ))).val = 0)
                 then fpOne p h1 else fpZero p hpos) := by
        by_cases h0 : (fpAdd (a₁ ⟨0, Nat.succ_pos n⟩) (fpAdd (fpMul c (a₂ ⟨0, Nat.succ_pos n⟩)) (a₃ ⟨0, Nat.succ_pos n⟩))).val = 0
        · by_cases ht : ∀ t : Fin n, (fpAdd (a₁ t.succ) (fpAdd (fpMul c (a₂ t.succ)) (a₃ t.succ))).val = 0
          · have hall : ∀ t : Fin (n + 1), (fpAdd (a₁ t) (fpAdd (fpMul c (a₂ t)) (a₃ t))).val = 0 := by
              intro t; cases t using Fin.cases with | zero => exact h0 | succ j => exact ht j
            rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn),
                ite_eq_left_iff.mpr (fun hn => absurd h0 hn),
                ite_eq_left_iff.mpr (fun hn => absurd ht hn), fpMul_one]
          · have hnot : ¬(∀ t : Fin (n + 1), (fpAdd (a₁ t) (fpAdd (fpMul c (a₂ t)) (a₃ t))).val = 0) :=
              fun hall => ht (fun j => hall j.succ)
            rw [ite_eq_right_iff.mpr (fun hy => absurd hy hnot),
                ite_eq_left_iff.mpr (fun hn => absurd h0 hn),
                ite_eq_right_iff.mpr (fun hy => absurd hy ht), fpMul_zero]
        · have hnot : ¬(∀ t : Fin (n + 1), (fpAdd (a₁ t) (fpAdd (fpMul c (a₂ t)) (a₃ t))).val = 0) :=
            fun hall => h0 (hall ⟨0, Nat.succ_pos n⟩)
          rw [ite_eq_right_iff.mpr (fun hy => absurd hy hnot),
              ite_eq_right_iff.mpr (fun hy => absurd hy h0), fpZero_mul]
      rw [hprod_ind, hc₁_eq, hCn_eq (fun t => a₁ t.succ) (fun t => a₂ t.succ) (fun t => a₃ t.succ)]
      simp only [allExps, foldr_fpAdd_flatMap, foldr_fpAdd_map]
      unfold sumFp
      -- Distribute `(∑_i ∑_j ∑_l F i j l) * (∑_e1 ∑_e2 ∑_e3 G e1 e2 e3)` cleanly:
      --   = ∑_i ∑_e1 ∑_j ∑_e2 ∑_l ∑_e3 (F i j l * G e1 e2 e3)!
      rw [foldr_fpAdd_mul_dist]
      apply foldr_fpAdd_congr hpos; intro i _
      apply foldr_fpAdd_congr hpos; intro e₁ _
      rw [foldr_fpAdd_mul_dist]
      apply foldr_fpAdd_congr hpos; intro j _
      apply foldr_fpAdd_congr hpos; intro e₂ _
      rw [foldr_fpAdd_mul_dist]
      apply foldr_fpAdd_congr hpos; intro l _
      apply foldr_fpAdd_congr hpos; intro e₃ _
      dsimp only [C]
      rw [vecCons_zero, vecCons_zero, vecCons_zero]
      have hts : ∀ (d : Fin p) (e : Fin n → Fin p), (fun t : Fin n => vecCons d e t.succ) = e :=
        fun _ _ => rfl
      rw [hts, hts, hts, monomEval_vecCons, monomEval_vecCons, monomEval_vecCons]
      have swap4 : ∀ a b d e : Fin p, fpMul (fpMul a b) (fpMul d e) = fpMul (fpMul a d) (fpMul b e) := by
        intro a b d e
        rw [fpMul_assoc, ← fpMul_assoc b d e, fpMul_comm b d, fpMul_assoc d b e, ← fpMul_assoc]
      rw [swap4]
      congr 1
      rw [swap4]
      congr 1
      exact swap4 _ _ _ _

/-- **MASTER ASYMMETRIC SLICE-RANK DECOMPOSITION OVER `𝔽_p^n`**:
    For EVERY prime `p`, EVERY `c : Fin p`, EVERY `n : Nat`, and EVERY asymmetric degree split
    `(d₁, d₂, d₃)` satisfying `(p - 1) * n ≤ d₁ + d₂ + d₃ + 2`, the equation indicator
    `1[a₁ + c*a₂ + a₃ = 0]` on `(𝔽_p^n)^3` decomposes into:
    - `M_p p n d₁` slices depending on `a₁` alone,
    - `M_p p n d₂` slices depending on `a₂` alone,
    - `M_p p n d₃` slices depending on `a₃` alone! -/
theorem indicator_asymmetric_slice_decomp {p : Nat} (hp : IsPrime p) (c : Fin p)
    (n d₁ d₂ d₃ : Nat) (hdeg : (p - 1) * n ≤ d₁ + d₂ + d₃ + 2) :
    ∃ (f₁ : Fin (M_p p n d₁) → (Fin n → Fin p) → Fin p)
      (g₁ : Fin (M_p p n d₁) → (Fin n → Fin p) → (Fin n → Fin p) → Fin p)
      (f₂ : Fin (M_p p n d₂) → (Fin n → Fin p) → Fin p)
      (g₂ : Fin (M_p p n d₂) → (Fin n → Fin p) → (Fin n → Fin p) → Fin p)
      (f₃ : Fin (M_p p n d₃) → (Fin n → Fin p) → Fin p)
      (g₃ : Fin (M_p p n d₃) → (Fin n → Fin p) → (Fin n → Fin p) → Fin p),
      ∀ a₁ a₂ a₃ : Fin n → Fin p,
        (if (∀ t : Fin n, (fpAdd (a₁ t) (fpAdd (fpMul c (a₂ t)) (a₃ t))).val = 0)
         then fpOne p (by have := hp.1; omega) else fpZero p (isPrime_pos hp)) =
        fpAdd (sumFp (isPrime_pos hp) (M_p p n d₁) (fun i => fpMul (f₁ i a₁) (g₁ i a₂ a₃)))
              (fpAdd (sumFp (isPrime_pos hp) (M_p p n d₂) (fun j => fpMul (f₂ j a₂) (g₂ j a₁ a₃)))
                     (sumFp (isPrime_pos hp) (M_p p n d₃) (fun k => fpMul (f₃ k a₃) (g₃ k a₁ a₂)))) := by
  have hpos := isPrime_pos hp
  have h1 : 1 < p := by have := hp.1; omega
  rcases fp_vec_indicator_poly_expand hp c n with ⟨C, hC_deg, hC_eq⟩
  let L₁ := monomsLe p n d₁
  let L₂ := monomsLe p n d₂
  let L₃ := monomsLe p n d₃
  let f₁ : Fin L₁.length → (Fin n → Fin p) → Fin p := fun i a₁ => monomEval h1 (L₁.get i) a₁
  let g₁ : Fin L₁.length → (Fin n → Fin p) → (Fin n → Fin p) → Fin p := fun i a₂ a₃ =>
    (allExps p n).foldr (fun e₂ acc₂ =>
      fpAdd ((allExps p n).foldr (fun e₃ acc₃ =>
        fpAdd (fpMul (C (L₁.get i) e₂ e₃)
                     (fpMul (monomEval h1 e₂ a₂) (monomEval h1 e₃ a₃))) acc₃) (fpZero p hpos)) acc₂) (fpZero p hpos)
  let f₂ : Fin L₂.length → (Fin n → Fin p) → Fin p := fun j a₂ => monomEval h1 (L₂.get j) a₂
  let g₂ : Fin L₂.length → (Fin n → Fin p) → (Fin n → Fin p) → Fin p := fun j a₁ a₃ =>
    (allExps p n).foldr (fun e₁ acc₁ =>
      fpAdd (if decide (monomDeg e₁ ≤ d₁) then fpZero p hpos
             else (allExps p n).foldr (fun e₃ acc₃ =>
               fpAdd (fpMul (C e₁ (L₂.get j) e₃)
                            (fpMul (monomEval h1 e₁ a₁) (monomEval h1 e₃ a₃))) acc₃) (fpZero p hpos)) acc₁) (fpZero p hpos)
  let f₃ : Fin L₃.length → (Fin n → Fin p) → Fin p := fun k a₃ => monomEval h1 (L₃.get k) a₃
  let g₃ : Fin L₃.length → (Fin n → Fin p) → (Fin n → Fin p) → Fin p := fun k a₁ a₂ =>
    (allExps p n).foldr (fun e₁ acc₁ =>
      fpAdd (if decide (monomDeg e₁ ≤ d₁) then fpZero p hpos
             else (allExps p n).foldr (fun e₂ acc₂ =>
               fpAdd (if decide (monomDeg e₂ ≤ d₂) then fpZero p hpos
                      else fpMul (C e₁ e₂ (L₃.get k))
                                 (fpMul (monomEval h1 e₁ a₁) (monomEval h1 e₂ a₂))) acc₂) (fpZero p hpos)) acc₁) (fpZero p hpos)
  refine ⟨f₁, g₁, f₂, g₂, f₃, g₃, fun a₁ a₂ a₃ => ?_⟩
  rw [hC_eq a₁ a₂ a₃]
  let term : (Fin n → Fin p) → (Fin n → Fin p) → (Fin n → Fin p) → Fin p := fun e₁ e₂ e₃ =>
    fpMul (C e₁ e₂ e₃) (fpMul (monomEval h1 e₁ a₁) (fpMul (monomEval h1 e₂ a₂) (monomEval h1 e₃ a₃)))
  have hS1 : sumFp hpos L₁.length (fun i => fpMul (f₁ i a₁) (g₁ i a₂ a₃)) =
      (allExps p n).foldr (fun e₁ acc₁ =>
        fpAdd ((allExps p n).foldr (fun e₂ acc₂ =>
          fpAdd ((allExps p n).foldr (fun e₃ acc₃ =>
            fpAdd (if decide (monomDeg e₁ ≤ d₁) then term e₁ e₂ e₃ else fpZero p hpos) acc₃) (fpZero p hpos)) acc₂) (fpZero p hpos)) acc₁) (fpZero p hpos) := by
    have hget := foldr_fpAdd_get hpos L₁ (fun e₁ => fpMul (monomEval h1 e₁ a₁)
      ((allExps p n).foldr (fun e₂ acc₂ =>
        fpAdd ((allExps p n).foldr (fun e₃ acc₃ =>
          fpAdd (fpMul (C e₁ e₂ e₃)
                       (fpMul (monomEval h1 e₂ a₂) (monomEval h1 e₃ a₃))) acc₃) (fpZero p hpos)) acc₂) (fpZero p hpos)))
    rw [show (sumFp hpos L₁.length (fun i => fpMul (f₁ i a₁) (g₁ i a₂ a₃))) = _ from hget]
    dsimp only [L₁, monomsLe]
    rw [foldr_fpAdd_filter]
    apply foldr_fpAdd_congr hpos; intro e₁ _
    by_cases hle1 : monomDeg e₁ ≤ d₁
    · simp only [hle1, decide_true, ↓reduceIte]
      rw [← foldr_fpAdd_mul_left]
      apply foldr_fpAdd_congr hpos; intro e₂ _
      rw [← foldr_fpAdd_mul_left]
      apply foldr_fpAdd_congr hpos; intro e₃ _
      dsimp only [term]
      rw [← fpMul_assoc, fpMul_comm (monomEval h1 e₁ a₁) (C e₁ e₂ e₃), fpMul_assoc]
    · simp only [hle1, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [foldr_fpAdd_congr hpos (allExps p n) _ (fun _ => fpZero p hpos) (fun _ _ => foldr_fpAdd_zero hpos _), foldr_fpAdd_zero]
  have hS2 : sumFp hpos L₂.length (fun j => fpMul (f₂ j a₂) (g₂ j a₁ a₃)) =
      (allExps p n).foldr (fun e₁ acc₁ =>
        fpAdd ((allExps p n).foldr (fun e₂ acc₂ =>
          fpAdd ((allExps p n).foldr (fun e₃ acc₃ =>
            fpAdd (if !decide (monomDeg e₁ ≤ d₁) && decide (monomDeg e₂ ≤ d₂) then term e₁ e₂ e₃ else fpZero p hpos) acc₃) (fpZero p hpos)) acc₂) (fpZero p hpos)) acc₁) (fpZero p hpos) := by
    have hget := foldr_fpAdd_get hpos L₂ (fun e₂ => fpMul (monomEval h1 e₂ a₂)
      ((allExps p n).foldr (fun e₁ acc₁ =>
        fpAdd (if decide (monomDeg e₁ ≤ d₁) then fpZero p hpos
               else (allExps p n).foldr (fun e₃ acc₃ =>
                 fpAdd (fpMul (C e₁ e₂ e₃)
                              (fpMul (monomEval h1 e₁ a₁) (monomEval h1 e₃ a₃))) acc₃) (fpZero p hpos)) acc₁) (fpZero p hpos)))
    rw [show (sumFp hpos L₂.length (fun j => fpMul (f₂ j a₂) (g₂ j a₁ a₃))) = _ from hget]
    dsimp only [L₂, monomsLe]
    rw [foldr_fpAdd_filter]
    have hpush : (allExps p n).foldr (fun e₂ acc₂ =>
        fpAdd (if decide (monomDeg e₂ ≤ d₂) then fpMul (monomEval h1 e₂ a₂)
          ((allExps p n).foldr (fun e₁ acc₁ =>
            fpAdd (if decide (monomDeg e₁ ≤ d₁) then fpZero p hpos
                   else (allExps p n).foldr (fun e₃ acc₃ =>
                     fpAdd (fpMul (C e₁ e₂ e₃) (fpMul (monomEval h1 e₁ a₁) (monomEval h1 e₃ a₃))) acc₃) (fpZero p hpos)) acc₁) (fpZero p hpos))
        else fpZero p hpos) acc₂) (fpZero p hpos) =
      (allExps p n).foldr (fun e₂ acc₂ =>
        fpAdd ((allExps p n).foldr (fun e₁ acc₁ =>
          fpAdd ((allExps p n).foldr (fun e₃ acc₃ =>
            fpAdd (if !decide (monomDeg e₁ ≤ d₁) && decide (monomDeg e₂ ≤ d₂) then term e₁ e₂ e₃ else fpZero p hpos) acc₃) (fpZero p hpos)) acc₁) (fpZero p hpos)) acc₂) (fpZero p hpos) := by
      apply foldr_fpAdd_congr hpos; intro e₂ _
      by_cases hle2 : monomDeg e₂ ≤ d₂
      · simp only [hle2, decide_true, Bool.and_true, ↓reduceIte]
        rw [← foldr_fpAdd_mul_left]
        apply foldr_fpAdd_congr hpos; intro e₁ _
        by_cases hle1 : monomDeg e₁ ≤ d₁
        · simp only [hle1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fpMul_zero]
          rw [foldr_fpAdd_zero]
        · simp only [hle1, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          rw [← foldr_fpAdd_mul_left]
          apply foldr_fpAdd_congr hpos; intro e₃ _
          dsimp only [term]
          rw [← fpMul_assoc, fpMul_comm (monomEval h1 e₂ a₂) (C e₁ e₂ e₃), fpMul_assoc,
              ← fpMul_assoc (monomEval h1 e₂ a₂), fpMul_comm (monomEval h1 e₂ a₂) (monomEval h1 e₁ a₁), fpMul_assoc]
      · simp only [hle2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [foldr_fpAdd_congr hpos (allExps p n) _ (fun _ => fpZero p hpos) (fun _ _ => foldr_fpAdd_zero hpos _), foldr_fpAdd_zero]
    rw [hpush, foldr_fpAdd_comm hpos]
  have hS3 : sumFp hpos L₃.length (fun k => fpMul (f₃ k a₃) (g₃ k a₁ a₂)) =
      (allExps p n).foldr (fun e₁ acc₁ =>
        fpAdd ((allExps p n).foldr (fun e₂ acc₂ =>
          fpAdd ((allExps p n).foldr (fun e₃ acc₃ =>
            fpAdd (if !decide (monomDeg e₁ ≤ d₁) && !decide (monomDeg e₂ ≤ d₂) && decide (monomDeg e₃ ≤ d₃) then term e₁ e₂ e₃ else fpZero p hpos) acc₃) (fpZero p hpos)) acc₂) (fpZero p hpos)) acc₁) (fpZero p hpos) := by
    have hget := foldr_fpAdd_get hpos L₃ (fun e₃ => fpMul (monomEval h1 e₃ a₃)
      ((allExps p n).foldr (fun e₁ acc₁ =>
        fpAdd (if decide (monomDeg e₁ ≤ d₁) then fpZero p hpos
               else (allExps p n).foldr (fun e₂ acc₂ =>
                 fpAdd (if decide (monomDeg e₂ ≤ d₂) then fpZero p hpos
                        else fpMul (C e₁ e₂ e₃)
                                   (fpMul (monomEval h1 e₁ a₁) (monomEval h1 e₂ a₂))) acc₂) (fpZero p hpos)) acc₁) (fpZero p hpos)))
    rw [show (sumFp hpos L₃.length (fun k => fpMul (f₃ k a₃) (g₃ k a₁ a₂))) = _ from hget]
    dsimp only [L₃, monomsLe]
    rw [foldr_fpAdd_filter]
    have hpush : (allExps p n).foldr (fun e₃ acc₃ =>
        fpAdd (if decide (monomDeg e₃ ≤ d₃) then fpMul (monomEval h1 e₃ a₃)
          ((allExps p n).foldr (fun e₁ acc₁ =>
            fpAdd (if decide (monomDeg e₁ ≤ d₁) then fpZero p hpos
                   else (allExps p n).foldr (fun e₂ acc₂ =>
                     fpAdd (if decide (monomDeg e₂ ≤ d₂) then fpZero p hpos
                            else fpMul (C e₁ e₂ e₃) (fpMul (monomEval h1 e₁ a₁) (monomEval h1 e₂ a₂))) acc₂) (fpZero p hpos)) acc₁) (fpZero p hpos))
        else fpZero p hpos) acc₃) (fpZero p hpos) =
      (allExps p n).foldr (fun e₃ acc₃ =>
        fpAdd ((allExps p n).foldr (fun e₁ acc₁ =>
          fpAdd ((allExps p n).foldr (fun e₂ acc₂ =>
            fpAdd (if !decide (monomDeg e₁ ≤ d₁) && !decide (monomDeg e₂ ≤ d₂) && decide (monomDeg e₃ ≤ d₃) then term e₁ e₂ e₃ else fpZero p hpos) acc₂) (fpZero p hpos)) acc₁) (fpZero p hpos)) acc₃) (fpZero p hpos) := by
      apply foldr_fpAdd_congr hpos; intro e₃ _
      by_cases hle3 : monomDeg e₃ ≤ d₃
      · simp only [hle3, decide_true, Bool.and_true, ↓reduceIte]
        rw [← foldr_fpAdd_mul_left]
        apply foldr_fpAdd_congr hpos; intro e₁ _
        by_cases hle1 : monomDeg e₁ ≤ d₁
        · simp only [hle1, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, fpMul_zero]
          rw [foldr_fpAdd_zero]
        · simp only [hle1, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [← foldr_fpAdd_mul_left]
          apply foldr_fpAdd_congr hpos; intro e₂ _
          by_cases hle2 : monomDeg e₂ ≤ d₂
          · simp only [hle2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fpMul_zero]
          · simp only [hle2, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            dsimp only [term]
            rw [← fpMul_assoc, fpMul_comm (monomEval h1 e₃ a₃) (C e₁ e₂ e₃), fpMul_assoc,
                ← fpMul_assoc (monomEval h1 e₃ a₃), fpMul_comm (monomEval h1 e₃ a₃) (monomEval h1 e₁ a₁), fpMul_assoc,
                fpMul_comm (monomEval h1 e₃ a₃) (monomEval h1 e₂ a₂)]
      · simp only [hle3, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [foldr_fpAdd_congr hpos (allExps p n) _ (fun _ => fpZero p hpos) (fun _ _ => foldr_fpAdd_zero hpos _), foldr_fpAdd_zero]
    rw [hpush, foldr_fpAdd_comm hpos]
    apply foldr_fpAdd_congr hpos; intro e₁ _
    rw [foldr_fpAdd_comm hpos]
  change _ = fpAdd (sumFp hpos L₁.length (fun i => fpMul (f₁ i a₁) (g₁ i a₂ a₃)))
               (fpAdd (sumFp hpos L₂.length (fun j => fpMul (f₂ j a₂) (g₂ j a₁ a₃)))
                      (sumFp hpos L₃.length (fun k => fpMul (f₃ k a₃) (g₃ k a₁ a₂))))
  rw [hS1, hS2, hS3]
  rw [← foldr_fpAdd_add, ← foldr_fpAdd_add]
  apply foldr_fpAdd_congr hpos; intro e₁ _
  rw [← foldr_fpAdd_add, ← foldr_fpAdd_add]
  apply foldr_fpAdd_congr hpos; intro e₂ _
  rw [← foldr_fpAdd_add, ← foldr_fpAdd_add]
  apply foldr_fpAdd_congr hpos; intro e₃ _
  by_cases h1le : monomDeg e₁ ≤ d₁
  · simp [h1le, fpAdd_zero]; rfl
  · by_cases h2le : monomDeg e₂ ≤ d₂
    · simp [h1le, h2le, fpZero_add, fpAdd_zero]; rfl
    · by_cases h3le : monomDeg e₃ ≤ d₃
      · simp [h1le, h2le, h3le, fpZero_add]; rfl
      · simp only [h1le, h2le, h3le, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, fpAdd_zero]
        rw [hC_deg e₁ e₂ e₃ (by omega), fpZero_mul]

end CosetDerangementZ6.FpSliceRank
