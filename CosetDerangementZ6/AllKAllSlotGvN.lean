/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.
PILLAR 3 — UNCONDITIONAL ALL-`k`, ALL-SLOT (`min_i`), ALL-COPRIME-`N` GENERALIZED VON NEUMANN
THEOREM & UNIVERSAL ALL-`k` `k`-AP-FREE INDICATOR TELESCOPING DEVIATION THEOREM
(ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO `Classical.choice`!)

Proves from pure Lean 4 core (`Init` only):
1. Constructive modular arithmetic, coprime bijections (`sumFin_mul_coprime`, zero `Classical.choice`!),
   exact integer Cauchy–Schwarz (`int_sumFin_cauchy_schwarz`), and iterated `2^m`-Hölder
   (`int_sumFin_pow_two_pow_le`).
2. All-`s` Gowers uniformity norms (`gowersNormPow N s f`) and shifted Gowers identity
   (`shiftedGowers_eq_gowersNormPow`).
3. **ALL-`k`, ALL-SLOT Generalized von Neumann Theorem** (`generalized_von_neumann_all_k_all_slot`):
   For EVERY `m ≥ 0` (`k = m + 1`), EVERY `N > m` coprime to `1, ..., m`, EVERY target slot
   `i : Fin (m + 1)`, and EVERY `fs : Fin (m + 1) → Fin N → Int` with `fs j x ^ 2 ≤ B ^ 2` (`j ≠ i`):
     `(apForm N hN m fs) ^ (2 ^ m) ≤ B ^ (m * 2 ^ m) * N ^ (2 ^ (m + 1) - (m + 1)) * ‖fs i‖_{U^m}^{2^m}`!
   (Closes the last-slot-only restriction of prior `CampaignV58` and strictly generalizes
   `open-math-agents` PR `#123695` / `#90508` from `k = 5, prime p ≥ 7` to ALL `k ≥ 2` and ALL coprime `N`!)
4. **Universal All-`k` Indicator Telescoping Deviation Theorem** (`apCount_deviation_gowers_all_k`):
   For EVERY `m ≥ 1`, EVERY `N > m` coprime to `1, ..., m`, and EVERY `E : Fin N → Bool`:
     `(N ^ (m + 1) * apCount E - N ^ 2 * |E| ^ (m + 1)) ^ (2 ^ m) ≤`
     `(m + 1) ^ (2 ^ m) * N ^ (m * 2 ^ m + 2 ^ (m + 1) - (m + 1)) * ‖N * 1_E - |E|‖_{U^m}^{2^m}`!
5. **Universal All-`k` `k`-AP-Free `U^{k-1}` Lower Bound** (`kap_free_gowers_lower_bound_all_k`)
   and explicit **`k = 5` Coprime-to-6 & Prime `p ≥ 7` Corollaries**
   (`k5_coprime6_gvn_telescoping_corollary`, `k5_prime_ge7_gvn_telescoping_corollary`):
     `(N ^ 2 * |E| ^ 5 - N ^ 5 * |E|) ^ 16 ≤ 5 ^ 16 * N ^ 91 * ‖N * 1_E - |E|‖_{U^4}^16`!
-/
import CosetDerangementZ6.FpSliceRank

namespace CosetDerangementZ6.AllKAllSlotGvN

open CosetDerangementZ6.FpSliceRank

/-! ### 1. Exact Arithmetic on `Fin N` and Constructive `sumFin` (Zero `Classical.choice`) -/

def finZero (N : Nat) (hN : 0 < N) : Fin N := ⟨0, hN⟩

def finAdd (N : Nat) (a b : Fin N) : Fin N :=
  ⟨(a.val + b.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def finNeg (N : Nat) (a : Fin N) : Fin N :=
  ⟨(N - a.val % N) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def finSub (N : Nat) (a b : Fin N) : Fin N := finAdd N a (finNeg N b)

def finMul (N : Nat) (a b : Fin N) : Fin N :=
  ⟨(a.val * b.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def finOfNat (N : Nat) (hN : 0 < N) (m : Nat) : Fin N := ⟨m % N, Nat.mod_lt _ hN⟩

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]; exact Int.mul_nonneg hn hn

theorem int_sq_nonneg (a : Int) : 0 ≤ a ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]; exact int_mul_self_nonneg a

theorem finAdd_assoc {N : Nat} (a b c : Fin N) :
    finAdd N (finAdd N a b) c = finAdd N a (finAdd N b c) := by
  apply Fin.ext
  show ((a.val + b.val) % N + c.val) % N = (a.val + (b.val + c.val) % N) % N
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem finAdd_comm {N : Nat} (a b : Fin N) : finAdd N a b = finAdd N b a := by
  apply Fin.ext
  show (a.val + b.val) % N = (b.val + a.val) % N
  rw [Nat.add_comm]

theorem finAdd_zero {N : Nat} (hN : 0 < N) (a : Fin N) :
    finAdd N a (finZero N hN) = a := by
  apply Fin.ext
  show (a.val + 0) % N = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

theorem finZero_add {N : Nat} (hN : 0 < N) (a : Fin N) :
    finAdd N (finZero N hN) a = a := by
  rw [finAdd_comm, finAdd_zero hN]

theorem finAdd_neg_cancel {N : Nat} (hN : 0 < N) (a : Fin N) :
    finAdd N a (finNeg N a) = finZero N hN := by
  apply Fin.ext
  show (a.val + (N - a.val % N) % N) % N = 0
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt]
  have ha : a.val < N := a.isLt
  have hsum : a.val + (N - a.val) = N := by omega
  rw [hsum, Nat.mod_self]

theorem finSub_add_cancel {N : Nat} (hN : 0 < N) (a b : Fin N) :
    finAdd N (finSub N a b) b = a := by
  unfold finSub
  rw [finAdd_assoc, finAdd_comm (finNeg N b) b, finAdd_neg_cancel hN b, finAdd_zero hN]

theorem finAdd_sub_cancel {N : Nat} (hN : 0 < N) (a b : Fin N) :
    finSub N (finAdd N a b) b = a := by
  unfold finSub
  rw [finAdd_assoc, finAdd_neg_cancel hN b, finAdd_zero hN]

theorem finMul_comm {N : Nat} (a b : Fin N) : finMul N a b = finMul N b a := by
  apply Fin.ext
  show (a.val * b.val) % N = (b.val * a.val) % N
  rw [Nat.mul_comm]

theorem finMul_assoc {N : Nat} (a b c : Fin N) :
    finMul N (finMul N a b) c = finMul N a (finMul N b c) := by
  apply Fin.ext
  show ((a.val * b.val) % N * c.val) % N = (a.val * ((b.val * c.val) % N)) % N
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem finMul_add {N : Nat} (a b c : Fin N) :
    finMul N a (finAdd N b c) = finAdd N (finMul N a b) (finMul N a c) := by
  apply Fin.ext
  show (a.val * ((b.val + c.val) % N)) % N = ((a.val * b.val) % N + (a.val * c.val) % N) % N
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

theorem finAdd_mul {N : Nat} (a b c : Fin N) :
    finMul N (finAdd N a b) c = finAdd N (finMul N a c) (finMul N b c) := by
  rw [finMul_comm, finMul_add, finMul_comm c a, finMul_comm c b]

theorem finMul_neg_left {N : Nat} (hN : 0 < N) (a b : Fin N) :
    finMul N (finNeg N a) b = finNeg N (finMul N a b) := by
  have h1 : finAdd N (finMul N a b) (finMul N (finNeg N a) b) = finZero N hN := by
    rw [← finAdd_mul, finAdd_neg_cancel hN a]
    apply Fin.ext; show (0 * b.val) % N = 0; simp
  have h2 := congrArg (finAdd N (finNeg N (finMul N a b))) h1
  rw [← finAdd_assoc, finAdd_comm (finNeg N _) (finMul N a b), finAdd_neg_cancel hN,
      finZero_add hN, finAdd_zero hN] at h2
  exact h2

theorem finSub_mul {N : Nat} (hN : 0 < N) (a b c : Fin N) :
    finMul N (finSub N a b) c = finSub N (finMul N a c) (finMul N b c) := by
  unfold finSub
  rw [finAdd_mul, finMul_neg_left hN b c]

theorem finAdd_sub_sub_cancel {N : Nat} (hN : 0 < N) (a b c : Fin N) :
    finSub N (finSub N a c) (finSub N b c) = finSub N a b := by
  have h : finAdd N (finSub N (finSub N a c) (finSub N b c)) (finSub N b c) =
           finAdd N (finSub N a b) (finSub N b c) := by
    rw [finSub_add_cancel hN]
    unfold finSub
    rw [finAdd_assoc, ← finAdd_assoc (finNeg N b) b (finNeg N c),
        finAdd_comm (finNeg N b) b, finAdd_neg_cancel hN, finZero_add hN]
  have h2 := congrArg (fun z => finSub N z (finSub N b c)) h
  rwa [finAdd_sub_cancel hN, finAdd_sub_cancel hN] at h2

theorem finSub_add_mul {N : Nat} (hN : 0 < N) (y c₀ c d : Fin N) :
    finAdd N (finSub N y (finMul N c₀ d)) (finMul N c d) =
    finAdd N y (finMul N (finSub N c c₀) d) := by
  rw [finSub_mul hN]
  unfold finSub
  rw [finAdd_assoc, finAdd_comm (finNeg N (finMul N c₀ d)) (finMul N c d)]

/-- Exact integer sum `∑_{x : Fin N} f x`. -/
def sumFin (N : Nat) (f : Fin N → Int) : Int :=
  ((List.finRange N).map f).sum

theorem sumFin_congr {N : Nat} {f g : Fin N → Int} (h : ∀ x, f x = g x) :
    sumFin N f = sumFin N g := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map f).sum = (l.map g).sum := by
    intro l; induction l with | nil => simp | cons a t ih => simp [h a, ih]
  exact aux (List.finRange N)

theorem sumFin_add {N : Nat} (f g : Fin N → Int) :
    sumFin N (fun x => f x + g x) = sumFin N f + sumFin N g := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
    intro l; induction l with | nil => simp | cons a t ih => simp [ih]; omega
  exact aux (List.finRange N)

theorem sumFin_sub {N : Nat} (f g : Fin N → Int) :
    sumFin N (fun x => f x - g x) = sumFin N f - sumFin N g := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
    intro l; induction l with | nil => simp | cons a t ih => simp [ih]; omega
  exact aux (List.finRange N)

theorem sumFin_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    sumFin N (fun x => c * f x) = c * sumFin N f := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
    intro l; induction l with | nil => simp | cons a t ih => simp [ih, Int.mul_add]
  exact aux (List.finRange N)

theorem sumFin_mul_right {N : Nat} (f : Fin N → Int) (c : Int) :
    sumFin N (fun x => f x * c) = sumFin N f * c := by
  have h1 := sumFin_mul_left c f
  rw [Int.mul_comm] at h1
  rw [← h1]
  exact sumFin_congr (fun x => Int.mul_comm (f x) c)

theorem sumFin_const {N : Nat} (c : Int) :
    sumFin N (fun _ => c) = (N : Int) * c := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map (fun _ => c)).sum = (l.length : Int) * c := by
    intro l; induction l with
    | nil => simp
    | cons _ t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rw [Int.natCast_add, Int.add_mul]
      change c + (t.length : Int) * c = (t.length : Int) * c + 1 * c
      rw [Int.one_mul, Int.add_comm]
  rw [aux (List.finRange N), List.length_finRange]

theorem sumFin_nonneg {N : Nat} {f : Fin N → Int} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ sumFin N f := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), 0 ≤ (l.map f).sum := by
    intro l; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons]; have := hf a; omega
  exact aux (List.finRange N)

theorem sumFin_le_sumFin {N : Nat} {f g : Fin N → Int} (h : ∀ x, f x ≤ g x) :
    sumFin N f ≤ sumFin N g := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map f).sum ≤ (l.map g).sum := by
    intro l; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega
  exact aux (List.finRange N)

theorem sumFin_comm {N M : Nat} (f : Fin N → Fin M → Int) :
    sumFin N (fun x => sumFin M (fun y => f x y)) =
    sumFin M (fun y => sumFin N (fun x => f x y)) := by
  unfold sumFin
  have aux : ∀ la : List (Fin N), ∀ lb : List (Fin M),
      (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
      (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
    intro la lb
    induction la with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction lb with
      | nil => simp
      | cons _ tb ihb => rw [List.map_cons, List.sum_cons, Int.zero_add]; exact ihb
    | cons a ta iha =>
      simp only [List.map_cons, List.sum_cons, iha]
      clear iha
      induction lb with
      | nil => simp
      | cons b tb ihb => simp only [List.map_cons, List.sum_cons]; omega
  exact aux (List.finRange N) (List.finRange M)

theorem list_sum_eq_of_nodup_equiv {α : Type} [DecidableEq α] (f : α → Int) :
    ∀ l₁ l₂ : List α, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      (l₁.map f).sum = (l₂.map f).sum := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    cases l₂ with
    | nil => simp
    | cons b _ => exfalso; exact List.not_mem_nil ((h b).mpr (List.mem_cons_self ..))
  | cons a t ih =>
    intro l₂ hnd₁ hnd₂ h
    have ha : a ∈ l₂ := (h a).mp (List.mem_cons_self ..)
    have hnd_e : (l₂.erase a).Nodup := hnd₂.erase a
    have not_mem_er : ∀ l : List α, l.Nodup → a ∉ l.erase a := by
      intro l; induction l with
      | nil => intro _; simp
      | cons b tb ihb =>
        intro hnd_l
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head, (List.nodup_cons.mp hnd_l).1]
        · have hbeq : ¬(b == a) = true := by simp [hba]
          simp only [List.erase_cons_tail hbeq, List.mem_cons, not_or]
          exact ⟨Ne.symm hba, ihb (List.nodup_cons.mp hnd_l).2⟩
    have heq_e : ∀ x, x ∈ t ↔ x ∈ l₂.erase a := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun he => (List.nodup_cons.mp hnd₁).1 (he ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((h x).mp (List.mem_cons_of_mem _ hx))
      · intro hx
        have hne : x ≠ a := fun hxa => not_mem_er l₂ hnd₂ (hxa ▸ hx)
        have hx2 := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp ((h x).mpr hx2) with rfl | hxt
        · exact absurd rfl hne
        · exact hxt
    have hsum_er : (l₂.map f).sum = f a + ((l₂.erase a).map f).sum := by
      clear ih heq_e hnd₁ hnd_e h t not_mem_er
      induction l₂ with
      | nil => cases ha
      | cons b tb ih2 =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head]
        · have hbeq : ¬(b == a) = true := by simp [hba]
          simp only [List.erase_cons_tail hbeq, List.map_cons, List.sum_cons]
          have ha_tb : a ∈ tb := by
            rcases List.mem_cons.mp ha with rfl | htb
            · exact absurd rfl hba
            · exact htb
          rw [ih2 (List.nodup_cons.mp hnd₂).2 ha_tb]
          omega
    rw [List.map_cons, List.sum_cons, hsum_er,
        ih (l₂.erase a) (List.nodup_cons.mp hnd₁).2 hnd_e heq_e]

theorem sumFin_bij {N : Nat} (φ ψ : Fin N → Fin N)
    (hleft : ∀ x, ψ (φ x) = x) (hright : ∀ y, φ (ψ y) = y) (f : Fin N → Int) :
    sumFin N (fun x => f (φ x)) = sumFin N f := by
  unfold sumFin
  have hmap : (List.finRange N).map (fun x => f (φ x)) = ((List.finRange N).map φ).map f := by
    rw [List.map_map]; rfl
  rw [hmap]
  apply list_sum_eq_of_nodup_equiv f
  · exact (List.nodup_finRange N).map φ (fun x y hne hfx => hne (by
      have := congrArg ψ hfx; rwa [hleft, hleft] at this))
  · exact List.nodup_finRange N
  · intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _; exact List.mem_map.mpr ⟨ψ y, List.mem_finRange _, hright y⟩

theorem sumFin_add_right {N : Nat} (hN : 0 < N) (a : Fin N) (f : Fin N → Int) :
    sumFin N (fun x => f (finAdd N x a)) = sumFin N f :=
  sumFin_bij (fun x => finAdd N x a) (fun y => finSub N y a)
    (fun x => finAdd_sub_cancel hN x a) (fun y => finSub_add_cancel hN y a) f

theorem sumFin_sub_right {N : Nat} (hN : 0 < N) (a : Fin N) (f : Fin N → Int) :
    sumFin N (fun x => f (finSub N x a)) = sumFin N f :=
  sumFin_bij (fun x => finSub N x a) (fun y => finAdd N y a)
    (fun x => finSub_add_cancel hN x a) (fun y => finAdd_sub_cancel hN y a) f

/-- Constructive modular inverse when `Nat.Coprime a.val N` and `0 < N` (ZERO `Classical.choice`!). -/
theorem exists_mod_inv {N : Nat} (hN : 0 < N) (a : Fin N) (hcop : Nat.Coprime a.val N) :
    ∃ b : Fin N, finMul N a b = finOfNat N hN 1 := by
  have hinj : ∀ x y : Fin N, finMul N a x = finMul N a y → x = y := by
    intro x y hxy
    have hmod : (a.val * x.val) % N = (a.val * y.val) % N := congrArg Fin.val hxy
    by_cases hle : x.val ≤ y.val
    · have hdiv : N ∣ a.val * (y.val - x.val) := by
        rw [Nat.mul_sub]
        have h1 : a.val * y.val = N * (a.val * y.val / N) + (a.val * y.val) % N := (Nat.div_add_mod _ _).symm
        have h2 : a.val * x.val = N * (a.val * x.val / N) + (a.val * x.val) % N := (Nat.div_add_mod _ _).symm
        refine ⟨a.val * y.val / N - a.val * x.val / N, ?_⟩
        rw [Nat.mul_sub]; omega
      rcases hcop.symm.dvd_of_dvd_mul_left hdiv with ⟨k, hk⟩
      have hlt : y.val - x.val < N := by have := y.isLt; omega
      have hk0 : k = 0 := by
        cases k with
        | zero => rfl
        | succ k' => have : N ≤ N * (k' + 1) := by rw [Nat.mul_succ]; omega
                     omega
      subst hk0; apply Fin.ext; omega
    · have hdiv : N ∣ a.val * (x.val - y.val) := by
        rw [Nat.mul_sub]
        have h1 : a.val * x.val = N * (a.val * x.val / N) + (a.val * x.val) % N := (Nat.div_add_mod _ _).symm
        have h2 : a.val * y.val = N * (a.val * y.val / N) + (a.val * y.val) % N := (Nat.div_add_mod _ _).symm
        refine ⟨a.val * x.val / N - a.val * y.val / N, ?_⟩
        rw [Nat.mul_sub]; omega
      rcases hcop.symm.dvd_of_dvd_mul_left hdiv with ⟨k, hk⟩
      have hlt : x.val - y.val < N := by have := x.isLt; omega
      have hk0 : k = 0 := by
        cases k with
        | zero => rfl
        | succ k' => have : N ≤ N * (k' + 1) := by rw [Nat.mul_succ]; omega
                     omega
      subst hk0; apply Fin.ext; omega
  let img := (List.finRange N).map (finMul N a)
  have hnd : img.Nodup := (List.nodup_finRange N).map (finMul N a) (fun _ _ hne h => hne (hinj _ _ h))
  have hlen : img.length = N := by simp [img]
  -- Decidable membership in `List (Fin N)` avoids `Classical.byContradiction` completely!
  have hmem : finOfNat N hN 1 ∈ img := by
    by_cases h : finOfNat N hN 1 ∈ img
    · exact h
    · exfalso
      let ext := finOfNat N hN 1 :: img
      have hnd_ext : ext.Nodup := List.nodup_cons.mpr ⟨h, hnd⟩
      have hsub : ∀ z, z ∈ ext → z ∈ List.finRange N := fun z _ => List.mem_finRange z
      have hle : ∀ l₁ l₂ : List (Fin N), l₁.Nodup → (∀ z, z ∈ l₁ → z ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁; induction l₁ with
        | nil => intros; simp
        | cons u t ih =>
          intro l₂ hnd₁ hsub₁
          have hu : u ∈ l₂ := hsub₁ u (List.mem_cons_self ..)
          have hsub_t : ∀ z, z ∈ t → z ∈ l₂.erase u := by
            intro z hz
            have hne : z ≠ u := fun he => (List.nodup_cons.mp hnd₁).1 (he ▸ hz)
            exact (List.mem_erase_of_ne hne).mpr (hsub₁ z (List.mem_cons_of_mem _ hz))
          have hih := ih (l₂.erase u) (List.nodup_cons.mp hnd₁).2 hsub_t
          have her : (l₂.erase u).length + 1 = l₂.length := by
            rw [List.length_erase_of_mem hu]
            have hpos : 0 < l₂.length := List.length_pos_of_mem hu
            omega
          simp only [List.length_cons]; omega
      have hbig := hle ext (List.finRange N) hnd_ext hsub
      simp [ext, hlen] at hbig; omega
  rcases List.mem_map.mp hmem with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

theorem sumFin_mul_coprime {N : Nat} (hN : 0 < N) (a : Fin N)
    (hcop : Nat.Coprime a.val N) (f : Fin N → Int) :
    sumFin N (fun x => f (finMul N a x)) = sumFin N f := by
  rcases exists_mod_inv hN a hcop with ⟨b, hab⟩
  have h1 : ∀ x : Fin N, finMul N (finOfNat N hN 1) x = x := by
    intro x; apply Fin.ext
    show ((1 % N) * x.val) % N = x.val
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt x.isLt]
  apply sumFin_bij (fun x => finMul N a x) (fun y => finMul N b y)
  · intro x; rw [← finMul_assoc, finMul_comm b a, hab, h1]
  · intro y; rw [← finMul_assoc, hab, h1]

/-! ### 2. Exact Integer Cauchy–Schwarz & Iterated `2^m`-Power Hölder -/

theorem int_sumFin_cauchy_schwarz {N : Nat} (f g : Fin N → Int) :
    (sumFin N (fun x => f x * g x)) ^ 2 ≤
    sumFin N (fun x => f x ^ 2) * sumFin N (fun x => g x ^ 2) := by
  unfold sumFin
  have hsq : ∀ u v : Int, 2 * u * v ≤ u * u + v * v := by
    intro u v
    have h0 : 0 ≤ (u - v) * (u - v) := int_mul_self_nonneg (u - v)
    have hexp : (u - v) * (u - v) = u * u + v * v - 2 * (u * v) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
    have hassoc : 2 * u * v = 2 * (u * v) := Int.mul_assoc 2 u v
    omega
  have hlin : ∀ (a b : Int) (l : List (Fin N)),
      2 * (a * b) * (l.map (fun x => f x * g x)).sum ≤
      a * a * (l.map (fun x => g x ^ 2)).sum + b * b * (l.map (fun x => f x ^ 2)).sum := by
    intro a b l; induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, Int.mul_add]
      have hterm : 2 * (a * b) * (f x * g x) ≤ a * a * (g x ^ 2) + b * b * (f x ^ 2) := by
        have h := hsq (a * g x) (b * f x)
        have h1 : 2 * (a * g x) * (b * f x) = 2 * (a * b) * (f x * g x) := by ac_rfl
        have h2 : (a * g x) * (a * g x) = a * a * (g x ^ 2) := by rw [Int.pow_succ, Int.pow_one]; ac_rfl
        have h3 : (b * f x) * (b * f x) = b * b * (f x ^ 2) := by rw [Int.pow_succ, Int.pow_one]; ac_rfl
        rw [h1, h2, h3] at h; exact h
      omega
  have hmain : ∀ l : List (Fin N),
      ((l.map (fun x => f x * g x)).sum) ^ 2 ≤
      (l.map (fun x => f x ^ 2)).sum * (l.map (fun x => g x ^ 2)).sum := by
    intro l; induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons]
      let P := (t.map (fun y => f y * g y)).sum
      let F2 := (t.map (fun y => f y ^ 2)).sum
      let G2 := (t.map (fun y => g y ^ 2)).sum
      change (f x * g x + P) ^ 2 ≤ (f x ^ 2 + F2) * (g x ^ 2 + G2)
      change P ^ 2 ≤ F2 * G2 at ih
      have hcross := hlin (f x) (g x) t
      change 2 * (f x * g x) * P ≤ f x * f x * G2 + g x * g x * F2 at hcross
      have hp2 : ∀ z : Int, z ^ 2 = z * z := fun z => by rw [Int.pow_succ, Int.pow_one]
      have hlhs : (f x * g x + P) ^ 2 = (f x ^ 2) * (g x ^ 2) + 2 * (f x * g x) * P + P ^ 2 := by
        rw [hp2, hp2, hp2, hp2, Int.add_mul, Int.mul_add, Int.mul_add]
        have h1 : (f x * g x) * (f x * g x) = (f x * f x) * (g x * g x) := by ac_rfl
        have h2 : P * (f x * g x) = (f x * g x) * P := Int.mul_comm ..
        have h3 : 2 * (f x * g x) * P = (f x * g x) * P + (f x * g x) * P := by
          rw [Int.mul_assoc 2 (f x * g x) P]; omega
        rw [h1, h2, h3]; omega
      have hrhs : (f x ^ 2 + F2) * (g x ^ 2 + G2) =
          (f x ^ 2) * (g x ^ 2) + (f x * f x * G2 + g x * g x * F2) + F2 * G2 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, hp2 (f x), hp2 (g x)]
        have h1 : F2 * (g x * g x) = g x * g x * F2 := Int.mul_comm ..
        rw [h1]; omega
      rw [hlhs, hrhs]; omega
  exact hmain (List.finRange N)

theorem int_sumFin_sq_le {N : Nat} (f : Fin N → Int) :
    (sumFin N f) ^ 2 ≤ (N : Int) * sumFin N (fun x => f x ^ 2) := by
  have h := int_sumFin_cauchy_schwarz (fun _ : Fin N => (1 : Int)) f
  have h1 : sumFin N (fun x => (1 : Int) * f x) = sumFin N f := sumFin_congr (fun _ => Int.one_mul _)
  have h2 : sumFin N (fun _ : Fin N => (1 : Int) ^ 2) = (N : Int) := by rw [sumFin_const]; simp
  rwa [h1, h2] at h

theorem int_pow_le_pow_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, a ^ k ≤ b ^ k := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have hb : 0 ≤ b := Int.le_trans ha hab
    have hbk : 0 ≤ b ^ k := Int.pow_nonneg hb
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha) (Int.mul_le_mul_of_nonneg_left hab hbk)

theorem int_sumFin_pow_two_pow_le {N : Nat} (f : Fin N → Int) :
    ∀ m : Nat, (sumFin N f) ^ (2 ^ m) ≤ (N : Int) ^ (2 ^ m - 1) * sumFin N (fun x => f x ^ (2 ^ m)) := by
  intro m; induction m generalizing f with
  | zero => simp [Int.pow_one]
  | succ m ih =>
    have hsq := int_sumFin_sq_le f
    have h0 : 0 ≤ (sumFin N f) ^ 2 := int_sq_nonneg _
    have hpow := int_pow_le_pow_of_nonneg h0 hsq (2 ^ m)
    have hlhs : ((sumFin N f) ^ 2) ^ (2 ^ m) = (sumFin N f) ^ (2 ^ (m + 1)) := by
      rw [← Int.pow_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hlhs, Int.mul_pow] at hpow
    have hih := ih (fun x => f x ^ 2)
    have hN0 : 0 ≤ (N : Int) ^ (2 ^ m) := Int.pow_nonneg (Int.natCast_nonneg N)
    have hstep := Int.le_trans hpow (Int.mul_le_mul_of_nonneg_left hih hN0)
    have hNexp : (N : Int) ^ (2 ^ m) * ((N : Int) ^ (2 ^ m - 1) * sumFin N (fun x => (f x ^ 2) ^ (2 ^ m))) =
        (N : Int) ^ (2 ^ (m + 1) - 1) * sumFin N (fun x => f x ^ (2 ^ (m + 1))) := by
      rw [← Int.mul_assoc, ← Int.pow_add]
      have hexp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      rw [hexp]; congr 1
      apply sumFin_congr; intro x
      rw [← Int.pow_mul, Nat.pow_succ, Nat.mul_comm]
    rwa [hNexp] at hstep

/-! ### 3. Exact Unnormalized Gowers Uniformity Norm `‖f‖_{U^s}^{2^s}` & `linForm` Engine -/

/-- Exact unnormalized Gowers uniformity norm power `‖f‖_{U^s}^{2^s}` over `Fin N`:
    - `s = 0`: `∑_x f(x)`
    - `s + 1`: `∑_h ‖Δ_h f‖_{U^s}^{2^s}`, where `(Δ_h f)(x) = f(x) * f(x + h)`. -/
def gowersNormPow (N : Nat) : Nat → (Fin N → Int) → Int
  | 0,     f => sumFin N f
  | s + 1, f => sumFin N (fun h => gowersNormPow N s (fun x => f x * f (finAdd N x h)))

/-- Shifted Gowers norm power along explicit shift multipliers `shifts : List (Fin N)`. -/
def shiftedGowers (N : Nat) : List (Fin N) → (Fin N → Int) → Int
  | [],        g => sumFin N g
  | a :: rest, g => sumFin N (fun h => shiftedGowers N rest (fun x => g x * g (finAdd N x (finMul N a h))))

theorem shiftedGowers_eq_gowersNormPow (N : Nat) (hN : 0 < N) :
    ∀ (shifts : List (Fin N)), (∀ a, a ∈ shifts → Nat.Coprime a.val N) →
      ∀ g : Fin N → Int, shiftedGowers N shifts g = gowersNormPow N shifts.length g := by
  intro shifts; induction shifts with
  | nil => intro _ g; rfl
  | cons a rest ih =>
    intro hcop g
    simp only [shiftedGowers, List.length_cons, gowersNormPow]
    have ha : Nat.Coprime a.val N := hcop a (List.mem_cons_self ..)
    have hrest : ∀ b, b ∈ rest → Nat.Coprime b.val N := fun b hb => hcop b (List.mem_cons_of_mem _ hb)
    have h1 : sumFin N (fun h => shiftedGowers N rest (fun x => g x * g (finAdd N x (finMul N a h)))) =
              sumFin N (fun h => gowersNormPow N rest.length (fun x => g x * g (finAdd N x (finMul N a h)))) :=
      sumFin_congr (fun h => ih hrest _)
    rw [h1]
    exact sumFin_mul_coprime hN a ha (fun h => gowersNormPow N rest.length (fun x => g x * g (finAdd N x h)))

/-- Exact integer product of a list. -/
def prodInt : List Int → Int
  | []     => 1
  | a :: t => a * prodInt t

/-- General multilinear AP-type form on `Fin N`. -/
def linForm (N : Nat) (pairs : List (Fin N × (Fin N → Int)))
    (c_last : Fin N) (g : Fin N → Int) : Int :=
  sumFin N (fun x => sumFin N (fun d =>
    prodInt (pairs.map (fun cf => cf.2 (finAdd N x (finMul N cf.1 d)))) *
    g (finAdd N x (finMul N c_last d))))

theorem linForm_step_cs (N : Nat) (hN : 0 < N) (B : Int) (_hB : 0 ≤ B)
    (c₀ : Fin N) (f₀ : Fin N → Int) (hf₀ : ∀ x, f₀ x ^ 2 ≤ B ^ 2)
    (rest : List (Fin N × (Fin N → Int))) (c_last : Fin N) (g : Fin N → Int) :
    linForm N ((c₀, f₀) :: rest) c_last g ^ 2 ≤
    (N : Int) * B ^ 2 *
      sumFin N (fun h =>
        linForm N
          (rest.map (fun cf =>
            (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h)))))
          (finSub N c_last c₀)
          (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h)))) := by
  have hreidx : linForm N ((c₀, f₀) :: rest) c_last g =
      sumFin N (fun y => f₀ y * sumFin N (fun d =>
        prodInt (rest.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d)))) *
        g (finAdd N y (finMul N (finSub N c_last c₀) d)))) := by
    unfold linForm
    rw [sumFin_comm]
    have hd : ∀ d : Fin N,
        sumFin N (fun x =>
          prodInt (((c₀, f₀) :: rest).map (fun cf => cf.2 (finAdd N x (finMul N cf.1 d)))) *
          g (finAdd N x (finMul N c_last d))) =
        sumFin N (fun y =>
          f₀ y * (prodInt (rest.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d)))) *
          g (finAdd N y (finMul N (finSub N c_last c₀) d)))) := by
      intro d
      rw [← sumFin_sub_right hN (finMul N c₀ d)]
      apply sumFin_congr; intro y
      simp only [List.map_cons, prodInt, finSub_add_cancel hN, Int.mul_assoc]
      congr 1; congr 1
      · congr 1
        induction rest with
        | nil => rfl
        | cons cf tl ih => simp only [List.map_cons, finSub_add_mul hN]
      · rw [finSub_add_mul hN]
    rw [sumFin_congr hd, sumFin_comm]
    exact sumFin_congr (fun y => sumFin_mul_left (f₀ y) _)
  rw [hreidx]
  let inner : Fin N → Int := fun y => sumFin N (fun d =>
    prodInt (rest.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d)))) *
    g (finAdd N y (finMul N (finSub N c_last c₀) d)))
  change (sumFin N (fun y => f₀ y * inner y)) ^ 2 ≤ _
  have hcs := int_sumFin_cauchy_schwarz f₀ inner
  have hf_bound : sumFin N (fun y => f₀ y ^ 2) ≤ (N : Int) * B ^ 2 := by
    rw [← sumFin_const (B ^ 2)]; exact sumFin_le_sumFin hf₀
  have hinner_nonneg : 0 ≤ sumFin N (fun y => inner y ^ 2) :=
    sumFin_nonneg (fun y => int_sq_nonneg _)
  have hstep1 := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hf_bound hinner_nonneg)
  have hexp : sumFin N (fun y => inner y ^ 2) =
      sumFin N (fun h =>
        linForm N
          (rest.map (fun cf =>
            (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h)))))
          (finSub N c_last c₀)
          (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h)))) := by
    let term : Fin N → Fin N → Int := fun y d =>
      prodInt (rest.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d)))) *
      g (finAdd N y (finMul N (finSub N c_last c₀) d))
    have hsq_exp : ∀ y : Fin N, inner y ^ 2 =
        sumFin N (fun d₁ => sumFin N (fun h => term y d₁ * term y (finAdd N d₁ h))) := by
      intro y
      change (sumFin N (fun d => term y d)) ^ 2 = _
      rw [Int.pow_succ, Int.pow_one, ← sumFin_mul_right]
      apply sumFin_congr; intro d₁
      rw [← sumFin_mul_left]
      have hcomm : sumFin N (fun h => term y d₁ * term y (finAdd N d₁ h)) =
                   sumFin N (fun h => term y d₁ * term y (finAdd N h d₁)) :=
        sumFin_congr (fun h => by rw [finAdd_comm])
      rw [hcomm, sumFin_add_right hN d₁ (fun d₂ => term y d₁ * term y d₂)]
    rw [sumFin_congr hsq_exp]
    have hsw1 : sumFin N (fun y => sumFin N (fun d₁ => sumFin N (fun h => term y d₁ * term y (finAdd N d₁ h)))) =
                sumFin N (fun h => sumFin N (fun y => sumFin N (fun d₁ => term y d₁ * term y (finAdd N d₁ h)))) := by
      have h1 : ∀ y, sumFin N (fun d₁ => sumFin N (fun h => term y d₁ * term y (finAdd N d₁ h))) =
                     sumFin N (fun h => sumFin N (fun d₁ => term y d₁ * term y (finAdd N d₁ h))) :=
        fun y => sumFin_comm _
      rw [sumFin_congr h1, sumFin_comm]
    rw [hsw1]
    apply sumFin_congr; intro h
    unfold linForm
    apply sumFin_congr; intro y
    apply sumFin_congr; intro d₁
    have hprod_eq : ∀ (l : List (Fin N × (Fin N → Int))),
        prodInt (l.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d₁)))) *
        prodInt (l.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) (finAdd N d₁ h))))) =
        prodInt ((l.map (fun cf =>
          (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h))))).map
          (fun cf => cf.2 (finAdd N y (finMul N cf.1 d₁)))) := by
      intro l; induction l with
      | nil => simp [prodInt]
      | cons cf tl ih =>
        simp only [List.map_cons, prodInt]
        have harg : finAdd N y (finMul N (finSub N cf.1 c₀) (finAdd N d₁ h)) =
                    finAdd N (finAdd N y (finMul N (finSub N cf.1 c₀) d₁))
                             (finMul N (finSub N cf.1 c₀) h) := by
          rw [finMul_add, finAdd_assoc]
        rw [harg, ← ih]; ac_rfl
    have hgarg : finAdd N y (finMul N (finSub N c_last c₀) (finAdd N d₁ h)) =
                 finAdd N (finAdd N y (finMul N (finSub N c_last c₀) d₁))
                          (finMul N (finSub N c_last c₀) h) := by
      rw [finMul_add, finAdd_assoc]
    dsimp only [term]
    rw [hgarg, ← hprod_eq rest]; ac_rfl
  rw [← hexp]; exact hstep1

theorem linForm_general_bound (N : Nat) (hN : 0 < N) :
    ∀ (m : Nat) (pairs : List (Fin N × (Fin N → Int))), pairs.length = m →
      ∀ (B : Int), 0 ≤ B →
      (∀ cf, cf ∈ pairs → ∀ x, cf.2 x ^ 2 ≤ B ^ 2) →
      ∀ (c_last : Fin N) (g : Fin N → Int),
        linForm N pairs c_last g ^ (2 ^ m) ≤
        B ^ (m * 2 ^ m) *
        (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
        shiftedGowers N (pairs.map (fun cf => finSub N c_last cf.1)) g := by
  intro m; induction m with
  | zero =>
    intro pairs hlen B _ _ c_last g
    cases pairs with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [Nat.pow_zero, Nat.zero_mul, Int.pow_zero, Int.one_mul,
                 Nat.zero_add, Nat.pow_one, List.map_nil, shiftedGowers]
      have hpow : (2 : Nat) - 1 = 1 := rfl
      rw [hpow, Int.pow_one, Int.pow_one]
      unfold linForm
      have h1 : sumFin N (fun x => sumFin N (fun d =>
                  prodInt (([] : List (Fin N × (Fin N → Int))).map (fun cf => cf.2 (finAdd N x (finMul N cf.1 d)))) *
                  g (finAdd N x (finMul N c_last d)))) = (N : Int) * sumFin N g := by
        rw [sumFin_comm]
        have hd : ∀ d : Fin N, sumFin N (fun x =>
            prodInt (([] : List (Fin N × (Fin N → Int))).map (fun cf => cf.2 (finAdd N x (finMul N cf.1 d)))) *
            g (finAdd N x (finMul N c_last d))) = sumFin N g := by
          intro d; simp only [List.map_nil, prodInt]
          rw [sumFin_congr (fun x => Int.one_mul _), sumFin_add_right hN (finMul N c_last d)]
        rw [sumFin_congr hd, sumFin_const]
      rw [h1]; exact Int.le_refl _
  | succ m ih =>
    intro pairs hlen B hB hbd c_last g
    cases pairs with
    | nil => simp at hlen
    | cons p0 rest =>
      rcases p0 with ⟨c₀, f₀⟩
      simp only [List.length_cons] at hlen
      have hrest_len : rest.length = m := by omega
      have hf₀ : ∀ x, f₀ x ^ 2 ≤ B ^ 2 := hbd (c₀, f₀) (List.mem_cons_self ..)
      have hcs := linForm_step_cs N hN B hB c₀ f₀ hf₀ rest c_last g
      have h0 : 0 ≤ linForm N ((c₀, f₀) :: rest) c_last g ^ 2 := int_sq_nonneg _
      have hpow := int_pow_le_pow_of_nonneg h0 hcs (2 ^ m)
      have hlhs : (linForm N ((c₀, f₀) :: rest) c_last g ^ 2) ^ (2 ^ m) =
                  linForm N ((c₀, f₀) :: rest) c_last g ^ (2 ^ (m + 1)) := by
        rw [← Int.pow_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hlhs, Int.mul_pow, Int.mul_pow] at hpow
      let F_h : Fin N → Int := fun h =>
        linForm N
          (rest.map (fun cf =>
            (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h)))))
          (finSub N c_last c₀)
          (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h)))
      have hhold := int_sumFin_pow_two_pow_le F_h m
      have hpref0 : 0 ≤ (N : Int) ^ (2 ^ m) * (B ^ 2) ^ (2 ^ m) :=
        Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg N)) (Int.pow_nonneg (Int.pow_nonneg hB))
      have hstep1 := Int.le_trans hpow (Int.mul_le_mul_of_nonneg_left hhold hpref0)
      have hih_each : ∀ h : Fin N,
          F_h h ^ (2 ^ m) ≤
          (B ^ 2) ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
          shiftedGowers N (rest.map (fun cf => finSub N c_last cf.1))
            (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h))) := by
        intro h
        let rest_h := rest.map (fun cf =>
          (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h))))
        have hlen_h : rest_h.length = m := by rw [List.length_map, hrest_len]
        have hbd_h : ∀ cf, cf ∈ rest_h → ∀ z, cf.2 z ^ 2 ≤ (B ^ 2) ^ 2 := by
          intro cf hcf z
          rcases List.mem_map.mp hcf with ⟨⟨c, f⟩, hmem, rfl⟩
          have h1 := hbd (c, f) (List.mem_cons_of_mem _ hmem) z
          have h2 := hbd (c, f) (List.mem_cons_of_mem _ hmem) (finAdd N z (finMul N (finSub N c c₀) h))
          dsimp only
          rw [Int.mul_pow, Int.pow_succ (B ^ 2), Int.pow_one]
          exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 (int_sq_nonneg _))
                             (Int.mul_le_mul_of_nonneg_right h1 (Int.pow_nonneg hB))
        have hsub := ih rest_h hlen_h (B ^ 2) (Int.pow_nonneg hB) hbd_h (finSub N c_last c₀)
          (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h)))
        have hshifts : rest_h.map (fun cf => finSub N (finSub N c_last c₀) cf.1) =
                       rest.map (fun cf => finSub N c_last cf.1) := by
          dsimp only [rest_h]; rw [List.map_map]
          have aux : ∀ l : List (Fin N × (Fin N → Int)),
              l.map (fun cf => finSub N (finSub N c_last c₀) (finSub N cf.1 c₀)) =
              l.map (fun cf => finSub N c_last cf.1) := by
            intro l; induction l with
            | nil => rfl
            | cons a t iht => simp only [List.map_cons, finAdd_sub_sub_cancel hN]
          exact aux rest
        rwa [hshifts] at hsub
      have hsum_le : sumFin N (fun h => F_h h ^ (2 ^ m)) ≤
          (B ^ 2) ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
          shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g := by
        simp only [List.map_cons, shiftedGowers]
        rw [← sumFin_mul_left]; exact sumFin_le_sumFin hih_each
      have hpref2_0 : 0 ≤ (N : Int) ^ (2 ^ m) * (B ^ 2) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) :=
        Int.mul_nonneg hpref0 (Int.pow_nonneg (Int.natCast_nonneg N))
      have hcomb := Int.le_trans hstep1 (by
        rw [← Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_left hsum_le hpref2_0)
      have hBexp : (B ^ 2) ^ (2 ^ m) * (B ^ 2) ^ (m * 2 ^ m) = B ^ ((m + 1) * 2 ^ (m + 1)) := by
        rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_add]; congr 1
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        have h1 : 2 * 2 ^ m = 2 ^ m * 2 := Nat.mul_comm ..
        have h2 : 2 * (m * 2 ^ m) = m * (2 ^ m * 2) := by ac_rfl
        omega
      have hNexp : (N : Int) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) =
                   (N : Int) ^ (2 ^ (m + 2) - (m + 2)) := by
        rw [← Int.pow_add, ← Int.pow_add]; congr 1
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : m + 1 ≤ 2 ^ (m + 1) := by
          have haux : ∀ k : Nat, k + 1 ≤ 2 ^ (k + 1) := by
            intro k; induction k with | zero => decide | succ j ihj => rw [Nat.pow_succ]; omega
          exact haux m
        have hp1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
        have hp2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_two]
        omega
      have hrew : (N : Int) ^ (2 ^ m) * (B ^ 2) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) *
                  ((B ^ 2) ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
                   shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g) =
                  B ^ ((m + 1) * 2 ^ (m + 1)) * (N : Int) ^ (2 ^ (m + 2) - (m + 2)) *
                  shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g := by
        calc (N : Int) ^ (2 ^ m) * (B ^ 2) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) *
             ((B ^ 2) ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
              shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g)
            = ((B ^ 2) ^ (2 ^ m) * (B ^ 2) ^ (m * 2 ^ m)) *
              ((N : Int) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) * (N : Int) ^ (2 ^ (m + 1) - (m + 1))) *
              shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g := by ac_rfl
          _ = B ^ ((m + 1) * 2 ^ (m + 1)) * (N : Int) ^ (2 ^ (m + 2) - (m + 2)) *
              shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g := by
                rw [hBexp, hNexp]
      rwa [hrew] at hcomb

/-! ### 4. HEADLINE THEOREM 3A — ALL-`k`, ALL-SLOT (`min_i`), ALL-COPRIME-`N` GENERALIZED VON NEUMANN -/

/-- Symmetric textbook `(m + 1)`-AP multilinear form on `Fin N`:
    `apForm N hN m fs = ∑_{x, d ∈ Fin N} ∏_{j = 0}^{m} fs j (x + j * d)`. -/
def apForm (N : Nat) (hN : 0 < N) (m : Nat) (fs : Fin (m + 1) → Fin N → Int) : Int :=
  sumFin N (fun x => sumFin N (fun d =>
    prodInt ((List.finRange (m + 1)).map (fun j => fs j (finAdd N x (finMul N (finOfNat N hN j.val) d))))))

/-- All slots in `Fin (m + 1)` other than target slot `i`. -/
def otherSlots (m : Nat) (i : Fin (m + 1)) : List (Fin (m + 1)) :=
  (List.finRange (m + 1)).filter (fun j => decide (j ≠ i))

theorem otherSlots_length (m : Nat) (i : Fin (m + 1)) :
    (otherSlots m i).length = m := by
  have haux : ∀ {α : Type} [DecidableEq α] (l : List α) (a : α),
      l.Nodup → a ∈ l → (l.filter (fun x => decide (x ≠ a))).length + 1 = l.length := by
    intro α _ l a; induction l with
    | nil => intro _ h; cases h
    | cons u t ih =>
      intro hnd hmem
      have hut : u ∉ t := (List.nodup_cons.mp hnd).1
      have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.filter_cons, List.length_cons]
      by_cases hua : u = a
      · subst hua
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hflt : t.filter (fun x => decide (x ≠ u)) = t := by
          clear ih hnd hmem
          induction t with
          | nil => rfl
          | cons v tv iht =>
            have hvu : v ≠ u := fun h => hut (h ▸ List.mem_cons_self ..)
            have hut' : u ∉ tv := fun h => hut (List.mem_cons_of_mem _ h)
            simp only [List.filter_cons, decide_eq_true hvu, ↓reduceIte,
                       iht hut' (List.nodup_cons.mp hndt).2]
        rw [hflt]
      · have hmemt : a ∈ t := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd rfl hua
          · exact ht
        simp only [decide_eq_true hua, ↓reduceIte, List.length_cons]
        have := ih hndt hmemt; omega
  have h := haux (List.finRange (m + 1)) i (List.nodup_finRange (m + 1)) (List.mem_finRange i)
  rw [List.length_finRange] at h
  unfold otherSlots; omega

theorem prodInt_extract_slot {α : Type} [DecidableEq α] (g : α → Int) (a : α) :
    ∀ l : List α, l.Nodup → a ∈ l →
      prodInt (l.map g) = prodInt ((l.filter (fun x => decide (x ≠ a))).map g) * g a := by
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons u t ih =>
    intro hnd hmem
    have hut : u ∉ t := (List.nodup_cons.mp hnd).1
    have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, prodInt, List.filter_cons]
    by_cases hua : u = a
    · subst hua
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hflt : t.filter (fun x => decide (x ≠ u)) = t := by
        clear ih hnd hmem
        induction t with
        | nil => rfl
        | cons v tv iht =>
          have hvu : v ≠ u := fun h => hut (h ▸ List.mem_cons_self ..)
          have hut' : u ∉ tv := fun h => hut (List.mem_cons_of_mem _ h)
          simp only [List.filter_cons, decide_eq_true hvu, ↓reduceIte,
                     iht hut' (List.nodup_cons.mp hndt).2]
      rw [hflt, Int.mul_comm]
    · have hmemt : a ∈ t := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl hua
        · exact ht
      simp only [decide_eq_true hua, ↓reduceIte, List.map_cons, prodInt]
      rw [ih hndt hmemt, Int.mul_assoc]

theorem apForm_eq_linForm_slot (N : Nat) (hN : 0 < N) (m : Nat)
    (fs : Fin (m + 1) → Fin N → Int) (i : Fin (m + 1)) :
    apForm N hN m fs =
    linForm N ((otherSlots m i).map (fun j => (finOfNat N hN j.val, fs j)))
      (finOfNat N hN i.val) (fs i) := by
  unfold apForm linForm otherSlots
  apply sumFin_congr; intro x
  apply sumFin_congr; intro d
  rw [prodInt_extract_slot (fun j => fs j (finAdd N x (finMul N (finOfNat N hN j.val) d))) i
        (List.finRange (m + 1)) (List.nodup_finRange _) (List.mem_finRange i)]
  rw [List.map_map]; rfl

/-- Elementary coprimality of complementary residue `N - d`: `gcd(d, N) = 1 ⇒ gcd(N - d, N) = 1`. -/
theorem nat_coprime_sub_of_coprime {d N : Nat} (hd : d ≤ N) (hcop : Nat.Coprime d N) :
    Nat.Coprime (N - d) N := by
  unfold Nat.Coprime at hcop ⊢
  have hg1 : Nat.gcd (N - d) N ∣ N - d := Nat.gcd_dvd_left _ _
  have hg2 : Nat.gcd (N - d) N ∣ N := Nat.gcd_dvd_right _ _
  have hgd' : Nat.gcd (N - d) N ∣ N - (N - d) := Nat.dvd_sub hg2 hg1
  have heq : N - (N - d) = d := by omega
  rw [heq] at hgd'
  exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hgd' hg2)

/-- **HEADLINE THEOREM 3A — UNCONDITIONAL ALL-`k`, ALL-SLOT (`min_i`), ALL-COPRIME-`N` GENERALIZED VON NEUMANN**:
    For EVERY `m : Nat` (`k = m + 1`), EVERY `N > m` coprime to `1, ..., m`, EVERY target slot
    `i : Fin (m + 1)`, and EVERY family `fs : Fin (m + 1) → Fin N → Int` with `fs j x ^ 2 ≤ B ^ 2`
    for all `j ≠ i`:
      `(apForm N hN m fs) ^ (2 ^ m) ≤ B ^ (m * 2 ^ m) * N ^ (2 ^ (m + 1) - (m + 1)) * ‖fs i‖_{U^m}^{2^m}`! -/
theorem generalized_von_neumann_all_k_all_slot (N : Nat) (hN : 0 < N) (m : Nat) (hNm : m < N)
    (hcop : ∀ t : Nat, 1 ≤ t → t ≤ m → Nat.Coprime t N)
    (B : Int) (hB : 0 ≤ B)
    (fs : Fin (m + 1) → Fin N → Int)
    (i : Fin (m + 1))
    (hbd : ∀ j : Fin (m + 1), j ≠ i → ∀ x : Fin N, fs j x ^ 2 ≤ B ^ 2) :
    (apForm N hN m fs) ^ (2 ^ m) ≤
    B ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
    gowersNormPow N m (fs i) := by
  rw [apForm_eq_linForm_slot N hN m fs i]
  let pairs := (otherSlots m i).map (fun j => (finOfNat N hN j.val, fs j))
  have hlen : pairs.length = m := by rw [List.length_map, otherSlots_length]
  have hbd_p : ∀ cf, cf ∈ pairs → ∀ x, cf.2 x ^ 2 ≤ B ^ 2 := by
    intro cf hcf x
    rcases List.mem_map.mp hcf with ⟨j, hj, rfl⟩
    have hjne : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
    exact hbd j hjne x
  have hmain := linForm_general_bound N hN m pairs hlen B hB hbd_p (finOfNat N hN i.val) (fs i)
  have hcop_shifts : ∀ a, a ∈ pairs.map (fun cf => finSub N (finOfNat N hN i.val) cf.1) → Nat.Coprime a.val N := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨cf, hcf, rfl⟩
    rcases List.mem_map.mp hcf with ⟨j, hj, rfl⟩
    have hjne : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
    have hj_ne_val : j.val ≠ i.val := fun h => hjne (Fin.ext h)
    have hi_ltN : i.val < N := by have := i.isLt; omega
    have hj_ltN : j.val < N := by have := j.isLt; omega
    have hval_raw : (finSub N (finOfNat N hN i.val) (finOfNat N hN j.val)).val =
                    (i.val + (N - j.val)) % N := by
      show ((i.val % N) + (N - (j.val % N) % N) % N) % N = (i.val + (N - j.val)) % N
      rw [Nat.mod_eq_of_lt hi_ltN, Nat.mod_eq_of_lt hj_ltN, Nat.mod_eq_of_lt hj_ltN, Nat.add_mod_mod]
    rw [hval_raw]
    by_cases hlt : j.val < i.val
    · have hsum : i.val + (N - j.val) = N + (i.val - j.val) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact hcop (i.val - j.val) (by omega) (by have := i.isLt; omega)
    · have hgt : i.val < j.val := by omega
      have hsum : i.val + (N - j.val) = N - (j.val - i.val) := by omega
      rw [hsum, Nat.mod_eq_of_lt (by omega)]
      exact nat_coprime_sub_of_coprime (by omega) (hcop (j.val - i.val) (by omega) (by have := j.isLt; omega))
  have hsg := shiftedGowers_eq_gowersNormPow N hN _ hcop_shifts (fs i)
  have hmlen : (pairs.map (fun cf => finSub N (finOfNat N hN i.val) cf.1)).length = m := by
    rw [List.length_map, hlen]
  rw [hmlen] at hsg
  rwa [hsg] at hmain

/-- **SIMULTANEOUS ALL-SLOT (`min_i`) COROLLARY**:
    When ALL `m + 1` functions satisfy `|fs j x| ≤ B`, the Generalized von Neumann bound
    holds simultaneously for EVERY slot `i : Fin (m + 1)`. -/
theorem generalized_von_neumann_all_k_simultaneous_min (N : Nat) (hN : 0 < N) (m : Nat) (hNm : m < N)
    (hcop : ∀ t : Nat, 1 ≤ t → t ≤ m → Nat.Coprime t N)
    (B : Int) (hB : 0 ≤ B)
    (fs : Fin (m + 1) → Fin N → Int)
    (hbd : ∀ j : Fin (m + 1), ∀ x : Fin N, fs j x ^ 2 ≤ B ^ 2) :
    ∀ i : Fin (m + 1),
      (apForm N hN m fs) ^ (2 ^ m) ≤
      B ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
      gowersNormPow N m (fs i) :=
  fun i => generalized_von_neumann_all_k_all_slot N hN m hNm hcop B hB fs i (fun j _ x => hbd j x)

/-! ### 5. HEADLINE THEOREMS 3B & 3C — UNIVERSAL ALL-`k` INDICATOR TELESCOPING & `k`-AP-FREE `U^{k-1}` BOUND -/

/-- Exact subset cardinality of `E : Fin N → Bool` as an integer. -/
def cardSubset (N : Nat) (E : Fin N → Bool) : Int :=
  sumFin N (fun x => if E x then (1 : Int) else 0)

/-- Exact count of all `(m + 1)`-APs `(x, d) ∈ Fin N × Fin N` (including `d = 0`) lying in `E`. -/
def apCount (N : Nat) (hN : 0 < N) (m : Nat) (E : Fin N → Bool) : Int :=
  apForm N hN m (fun _ x => if E x then (1 : Int) else 0)

/-- A subset `E : Fin N → Bool` is **nonzero-step `(m + 1)`-AP-free** on `Fin N` iff
    no `x, d : Fin N` with `d.val ≠ 0` has `E(x + j*d) = true` for all `j : Fin (m + 1)`. -/
def IsNonzeroStepAPFree (N : Nat) (hN : 0 < N) (m : Nat) (E : Fin N → Bool) : Prop :=
  ∀ x d : Fin N, d.val ≠ 0 → ∃ j : Fin (m + 1), E (finAdd N x (finMul N (finOfNat N hN j.val) d)) = false

/-- Cleared-integer balanced indicator `g_E(x) = N * 1_E(x) - |E|` (exact integers, zero floats!). -/
def balancedInd (N : Nat) (E : Fin N → Bool) : Fin N → Int :=
  fun x => (if E x then (N : Int) else 0) - cardSubset N E

theorem cardSubset_bounds (N : Nat) (E : Fin N → Bool) :
    0 ≤ cardSubset N E ∧ cardSubset N E ≤ (N : Int) := by
  constructor
  · exact sumFin_nonneg (fun x => by cases E x <;> decide)
  · have h := sumFin_le_sumFin (f := fun x => if E x then (1 : Int) else 0) (g := fun _ => (1 : Int))
      (fun x => by cases E x <;> decide)
    rw [sumFin_const, Int.mul_one] at h; exact h

theorem apForm_scale (N : Nat) (hN : 0 < N) (m : Nat) (c : Int) (fs : Fin (m + 1) → Fin N → Int) :
    apForm N hN m (fun j x => c * fs j x) = c ^ (m + 1) * apForm N hN m fs := by
  unfold apForm
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro x
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro d
  have hprod : ∀ l : List (Fin (m + 1)),
      prodInt (l.map (fun j => c * fs j (finAdd N x (finMul N (finOfNat N hN j.val) d)))) =
      c ^ l.length * prodInt (l.map (fun j => fs j (finAdd N x (finMul N (finOfNat N hN j.val) d)))) := by
    intro l; induction l with
    | nil => simp [prodInt]
    | cons j t ih =>
      simp only [List.map_cons, prodInt, List.length_cons, ih, Int.pow_succ]
      ac_rfl
  rw [hprod (List.finRange (m + 1)), List.length_finRange]

theorem apForm_const (N : Nat) (hN : 0 < N) (m : Nat) (c : Int) :
    apForm N hN m (fun _ _ => c) = (N : Int) ^ 2 * c ^ (m + 1) := by
  unfold apForm
  have hprod : ∀ l : List (Fin (m + 1)), prodInt (l.map (fun _ => c)) = c ^ l.length := by
    intro l; induction l with
    | nil => simp [prodInt]
    | cons _ t ih => simp only [List.map_cons, prodInt, List.length_cons, ih, Int.pow_succ, Int.mul_comm]
  have hinner : ∀ x : Fin N, sumFin N (fun _ => prodInt ((List.finRange (m + 1)).map (fun _ => c))) =
                             (N : Int) * c ^ (m + 1) := by
    intro x; rw [hprod, List.length_finRange, sumFin_const]
  rw [sumFin_congr hinner, sumFin_const, ← Int.mul_assoc]
  congr 1; rw [Int.pow_succ, Int.pow_one]

/-- Multilinearity of `apForm` in a single slot `r : Fin (m + 1)`:
    if `fs₁` and `fs₂` agree outside `r`, then `apForm fs₁ - apForm fs₂ = apForm (replace r with fs₁ r - fs₂ r)`. -/
theorem apForm_sub_at_slot (N : Nat) (hN : 0 < N) (m : Nat)
    (r : Fin (m + 1)) (fs₁ fs₂ : Fin (m + 1) → Fin N → Int)
    (hagree : ∀ j : Fin (m + 1), j ≠ r → fs₁ j = fs₂ j) :
    apForm N hN m fs₁ - apForm N hN m fs₂ =
    apForm N hN m (fun j x => if j = r then fs₁ r x - fs₂ r x else fs₁ j x) := by
  rw [apForm_eq_linForm_slot N hN m fs₁ r,
      apForm_eq_linForm_slot N hN m fs₂ r,
      apForm_eq_linForm_slot N hN m (fun j x => if j = r then fs₁ r x - fs₂ r x else fs₁ j x) r]
  unfold linForm
  rw [← sumFin_sub]
  apply sumFin_congr; intro x
  rw [← sumFin_sub]
  apply sumFin_congr; intro d
  have hmap_eq : ∀ (fsA fsB : Fin (m + 1) → Fin N → Int),
      (∀ j : Fin (m + 1), j ≠ r → fsA j = fsB j) →
      ((otherSlots m r).map (fun j => (finOfNat N hN j.val, fsA j))).map
        (fun cf => cf.2 (finAdd N x (finMul N cf.1 d))) =
      ((otherSlots m r).map (fun j => (finOfNat N hN j.val, fsB j))).map
        (fun cf => cf.2 (finAdd N x (finMul N cf.1 d))) := by
    intro fsA fsB hAB
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hjne : j ≠ r := of_decide_eq_true (List.mem_filter.mp hj).2
    simp only [Function.comp]
    rw [hAB j hjne]
  have h1 := hmap_eq fs₁ fs₂ hagree
  have h2 := hmap_eq fs₁ (fun j z => if j = r then fs₁ r z - fs₂ r z else fs₁ j z)
    (fun j hjne => by funext z; simp only [hjne, ↓reduceIte])
  rw [← h1, ← h2]
  simp only [↓reduceIte, Int.mul_sub]

/-- Exact finite telescoping identity: `f 0 - f n = ∑_{r : Fin n} (f r - f (r + 1))`. -/
theorem sumFin_telescope (n : Nat) (f : Nat → Int) :
    f 0 - f n = sumFin n (fun r => f r.val - f (r.val + 1)) := by
  induction n with
  | zero => unfold sumFin; simp
  | succ n ih =>
    have hfr : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
      have aux : ∀ k : Nat, List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          calc List.finRange (k + 1 + 1)
              = 0 :: (List.finRange (k + 1)).map Fin.succ := @List.finRange_succ (k + 1)
            _ = 0 :: ((List.finRange k).map Fin.castSucc ++ [Fin.last k]).map Fin.succ := by rw [ihk]
            _ = (0 :: ((List.finRange k).map Fin.castSucc).map Fin.succ) ++ [Fin.succ (Fin.last k)] := by
                rw [List.map_append, List.map_cons, List.map_nil, List.cons_append]
            _ = ((0 :: (List.finRange k).map Fin.succ).map Fin.castSucc) ++ [Fin.last (k + 1)] := by
                rw [List.map_cons, List.map_map, List.map_map]
                have h0 : Fin.castSucc (0 : Fin (k + 1)) = (0 : Fin (k + 1 + 1)) := rfl
                have hcomp : (@Fin.succ (k + 1) ∘ @Fin.castSucc k) = (@Fin.castSucc (k + 1) ∘ @Fin.succ k) := by
                  funext x; apply Fin.ext; rfl
                have hlast : Fin.succ (Fin.last k) = Fin.last (k + 1) := by apply Fin.ext; rfl
                rw [h0, hcomp, hlast]
            _ = (List.finRange (k + 1)).map Fin.castSucc ++ [Fin.last (k + 1)] := by
                rw [← @List.finRange_succ k]
      exact aux n
    unfold sumFin
    rw [hfr, List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Int.add_zero]
    have hcast : ((List.finRange n).map ((fun r : Fin (n + 1) => f r.val - f (r.val + 1)) ∘ Fin.castSucc)).sum =
                 sumFin n (fun r => f r.val - f (r.val + 1)) := rfl
    rw [hcast, ← ih]
    simp only [Fin.val_last]; omega

/-- **HEADLINE THEOREM 3B — UNIVERSAL ALL-`k` INDICATOR TELESCOPING DEVIATION THEOREM**:
    For EVERY `m ≥ 1` (`k = m + 1`), EVERY `N > m` coprime to `1, ..., m`, and EVERY `E : Fin N → Bool`:
      `(N ^ (m + 1) * apCount N hN m E - N ^ 2 * |E| ^ (m + 1)) ^ (2 ^ m) ≤`
      `(m + 1) ^ (2 ^ m) * N ^ (m * 2 ^ m + 2 ^ (m + 1) - (m + 1)) * ‖N * 1_E - |E|‖_{U^m}^{2^m}`!
    Exact cleared-integer Gowers deviation inequality for EVERY `k ≥ 2` and EVERY coprime `N`! -/
theorem apCount_deviation_gowers_all_k (N : Nat) (hN : 0 < N) (m : Nat) (hNm : m < N)
    (hcop : ∀ t : Nat, 1 ≤ t → t ≤ m → Nat.Coprime t N)
    (E : Fin N → Bool) :
    ((N : Int) ^ (m + 1) * apCount N hN m E - (N : Int) ^ 2 * cardSubset N E ^ (m + 1)) ^ (2 ^ m) ≤
    ((m + 1 : Nat) : Int) ^ (2 ^ m) *
    (N : Int) ^ (m * 2 ^ m + (2 ^ (m + 1) - (m + 1))) *
    gowersNormPow N m (balancedInd N E) := by
  let F_E : Fin N → Int := fun x => if E x then (N : Int) else 0
  let C_E : Fin N → Int := fun _ => cardSubset N E
  let hyb : Nat → Fin (m + 1) → Fin N → Int := fun r j => if j.val < r then C_E else F_E
  have hhyb0 : apForm N hN m (hyb 0) = (N : Int) ^ (m + 1) * apCount N hN m E := by
    have hfun : hyb 0 = fun _ x => (N : Int) * (if E x then (1 : Int) else 0) := by
      funext j x; dsimp only [hyb, F_E]
      have h0 : ¬(j.val < 0) := Nat.not_lt_zero _
      simp only [h0, ↓reduceIte]
      cases E x <;> simp
    rw [hfun, apForm_scale]; rfl
  have hhyb_end : apForm N hN m (hyb (m + 1)) = (N : Int) ^ 2 * cardSubset N E ^ (m + 1) := by
    have hfun : hyb (m + 1) = fun _ _ => cardSubset N E := by
      funext j x; dsimp only [hyb, C_E]
      simp only [j.isLt, ↓reduceIte]
    rw [hfun, apForm_const]
  let term : Fin (m + 1) → Int := fun r => apForm N hN m (hyb r.val) - apForm N hN m (hyb (r.val + 1))
  have htel : (N : Int) ^ (m + 1) * apCount N hN m E - (N : Int) ^ 2 * cardSubset N E ^ (m + 1) =
              sumFin (m + 1) term := by
    rw [← hhyb0, ← hhyb_end]
    exact sumFin_telescope (m + 1) (fun r => apForm N hN m (hyb r))
  rw [htel]
  have hhold := int_sumFin_pow_two_pow_le term m
  -- Bound each of the `m + 1` telescoping terms via ALL-SLOT GvN at slot `r` with `B = N`!
  have hcb := cardSubset_bounds N E
  have hF_bd : ∀ x : Fin N, F_E x ^ 2 ≤ (N : Int) ^ 2 := by
    intro x; dsimp only [F_E]; cases E x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact int_sq_nonneg _
    · simp only [↓reduceIte]; exact Int.le_refl _
  have hC_bd : ∀ x : Fin N, C_E x ^ 2 ≤ (N : Int) ^ 2 := by
    intro x; dsimp only [C_E]
    exact int_pow_le_pow_of_nonneg hcb.1 hcb.2 2
  have hterm_le : ∀ r : Fin (m + 1),
      term r ^ (2 ^ m) ≤
      (N : Int) ^ (m * 2 ^ m + (2 ^ (m + 1) - (m + 1))) * gowersNormPow N m (balancedInd N E) := by
    intro r
    have hsub : term r = apForm N hN m (fun j x => if j = r then balancedInd N E x else hyb r.val j x) := by
      dsimp only [term]
      have hagree : ∀ j : Fin (m + 1), j ≠ r → hyb r.val j = hyb (r.val + 1) j := by
        intro j hjne
        have hne : j.val ≠ r.val := fun h => hjne (Fin.ext h)
        funext x; dsimp only [hyb]
        by_cases hlt : j.val < r.val
        · have hlt' : j.val < r.val + 1 := by omega
          simp only [hlt, hlt', ↓reduceIte]
        · have hge' : ¬(j.val < r.val + 1) := by omega
          simp only [hlt, hge', ↓reduceIte]
      rw [apForm_sub_at_slot N hN m r (hyb r.val) (hyb (r.val + 1)) hagree]
      congr 1; funext j x
      by_cases hjr : j = r
      · subst hjr
        simp only [↓reduceIte, hyb, Nat.lt_irrefl, Nat.lt_succ_self]; rfl
      · simp only [hjr, ↓reduceIte]
    rw [hsub]
    have hfs_bd : ∀ j : Fin (m + 1), j ≠ r → ∀ x : Fin N,
        (if j = r then balancedInd N E x else hyb r.val j x) ^ 2 ≤ (N : Int) ^ 2 := by
      intro j hjne x
      simp only [hjne, ↓reduceIte, hyb]
      by_cases hlt : j.val < r.val
      · simp only [hlt, ↓reduceIte]; exact hC_bd x
      · simp only [hlt, ↓reduceIte]; exact hF_bd x
    have hgvn := generalized_von_neumann_all_k_all_slot N hN m hNm hcop (N : Int) (Int.natCast_nonneg N)
      (fun j x => if j = r then balancedInd N E x else hyb r.val j x) r hfs_bd
    have hslot_eq : (fun x => if r = r then balancedInd N E x else hyb r.val r x) = balancedInd N E := by
      funext x; simp only [↓reduceIte]
    rw [hslot_eq, ← Int.pow_add] at hgvn
    exact hgvn
  have hsum_le : sumFin (m + 1) (fun r => term r ^ (2 ^ m)) ≤
      ((m + 1 : Nat) : Int) *
      ((N : Int) ^ (m * 2 ^ m + (2 ^ (m + 1) - (m + 1))) * gowersNormPow N m (balancedInd N E)) := by
    rw [← sumFin_const]
    exact sumFin_le_sumFin hterm_le
  have hm_nonneg : 0 ≤ ((m + 1 : Nat) : Int) ^ (2 ^ m - 1) :=
    Int.pow_nonneg (Int.natCast_nonneg (m + 1))
  have hcomb := Int.le_trans hhold (Int.mul_le_mul_of_nonneg_left hsum_le hm_nonneg)
  have hexp_m : ((m + 1 : Nat) : Int) ^ (2 ^ m - 1) * ((m + 1 : Nat) : Int) =
                ((m + 1 : Nat) : Int) ^ (2 ^ m) := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsub : (2 ^ m - 1).succ = 2 ^ m := by omega
    rw [← Int.pow_succ, hsub]
  rw [← Int.mul_assoc, ← Int.mul_assoc, hexp_m] at hcomb
  exact hcomb

/-- Exact `apCount = |E|` for any nonzero-step `(m + 1)`-AP-free subset `E ⊆ Fin N`. -/
theorem apCount_eq_cardSubset_of_apFree (N : Nat) (hN : 0 < N) (m : Nat)
    (E : Fin N → Bool) (hfree : IsNonzeroStepAPFree N hN m E) :
    apCount N hN m E = cardSubset N E := by
  unfold apCount apForm cardSubset
  apply sumFin_congr; intro x
  -- Isolate `d = 0` from `d ≠ 0`!
  have hprod_zero :
      prodInt ((List.finRange (m + 1)).map (fun j => if E (finAdd N x (finMul N (finOfNat N hN j.val) (finZero N hN))) then (1 : Int) else 0)) =
      if E x then (1 : Int) else 0 := by
    have hmul0 : ∀ j : Fin (m + 1), finAdd N x (finMul N (finOfNat N hN j.val) (finZero N hN)) = x := by
      intro j; apply Fin.ext
      show (x.val + ((j.val % N) * 0) % N) % N = x.val
      simp [Nat.mod_eq_of_lt x.isLt]
    have hcongr : (List.finRange (m + 1)).map (fun j => if E (finAdd N x (finMul N (finOfNat N hN j.val) (finZero N hN))) then (1 : Int) else 0) =
                  (List.finRange (m + 1)).map (fun _ => if E x then (1 : Int) else 0) :=
      List.map_congr_left (fun j _ => by rw [hmul0 j])
    rw [hcongr]
    have hpow : ∀ (k : Nat) (b : Bool),
        prodInt ((List.finRange (k + 1)).map (fun _ => if b then (1 : Int) else 0)) = if b then 1 else 0 := by
      intro k b
      have aux : ∀ l : List (Fin (k + 1)), l ≠ [] →
          prodInt (l.map (fun _ => if b then (1 : Int) else 0)) = if b then 1 else 0 := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons _ t ih =>
          intro _
          cases t with
          | nil => simp [prodInt]
          | cons u tu =>
            change (if b then (1 : Int) else 0) * prodInt ((u :: tu).map (fun _ => if b then (1 : Int) else 0)) = _
            rw [ih (List.cons_ne_nil u tu)]
            cases b <;> rfl
      apply aux (List.finRange (k + 1))
      intro hnil
      have hlen := congrArg List.length hnil
      simp at hlen
    exact hpow m (E x)
  have hprod_nz : ∀ d : Fin N, d.val ≠ 0 →
      prodInt ((List.finRange (m + 1)).map (fun j => if E (finAdd N x (finMul N (finOfNat N hN j.val) d)) then (1 : Int) else 0)) = 0 := by
    intro d hd
    rcases hfree x d hd with ⟨j₀, hj₀⟩
    have hzero_mem : (0 : Int) ∈ (List.finRange (m + 1)).map
        (fun j => if E (finAdd N x (finMul N (finOfNat N hN j.val) d)) then (1 : Int) else 0) :=
      List.mem_map.mpr ⟨j₀, List.mem_finRange _, by rw [hj₀]; rfl⟩
    have hprod_zero_of_mem : ∀ l : List Int, (0 : Int) ∈ l → prodInt l = 0 := by
      intro l; induction l with
      | nil => intro h; cases h
      | cons a t ih =>
        intro hm; simp only [prodInt]
        rcases List.mem_cons.mp hm with rfl | ht
        · exact Int.zero_mul _
        · rw [ih ht, Int.mul_zero]
    exact hprod_zero_of_mem _ hzero_mem
  -- Sum over `Fin N`: only `d = finZero N hN` survives!
  have hsum_delta : ∀ (f : Fin N → Int), (∀ d : Fin N, d.val ≠ 0 → f d = 0) →
      sumFin N f = f (finZero N hN) := by
    intro f hnz
    unfold sumFin
    have hsplit : ∀ (k : Nat) (hk : 0 < k) (g : Fin k → Int),
        (∀ d : Fin k, d.val ≠ 0 → g d = 0) →
        ((List.finRange k).map g).sum = g ⟨0, hk⟩ := by
      intro k hk g hgz
      cases k with
      | zero => omega
      | succ k' =>
        rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        have htail : ((List.finRange k').map (g ∘ Fin.succ)).sum = 0 := by
          have aux : ∀ l : List (Fin k'), (l.map (g ∘ Fin.succ)).sum = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons u t ih =>
              simp only [List.map_cons, List.sum_cons, Function.comp, ih, Int.add_zero]
              exact hgz u.succ (Nat.succ_ne_zero u.val)
          exact aux (List.finRange k')
        rw [htail, Int.add_zero]; rfl
    exact hsplit N hN f hnz
  rw [hsum_delta _ hprod_nz]
  exact hprod_zero

/-- **HEADLINE THEOREM 3C — UNIVERSAL ALL-`k` `k`-AP-FREE `U^{k-1}` LOWER BOUND**:
    For EVERY `m ≥ 1` (`k = m + 1 ≥ 2`), EVERY `N > m` coprime to `1, ..., m`, and EVERY
    nonzero-step `(m + 1)`-AP-free subset `E ⊆ Fin N`:
      `(N ^ 2 * |E| ^ (m + 1) - N ^ (m + 1) * |E|) ^ (2 ^ m) ≤`
      `(m + 1) ^ (2 ^ m) * N ^ (m * 2 ^ m + 2 ^ (m + 1) - (m + 1)) * ‖N * 1_E - |E|‖_{U^m}^{2^m}`! -/
theorem kap_free_gowers_lower_bound_all_k (N : Nat) (hN : 0 < N) (m : Nat) (hm : 1 ≤ m) (hNm : m < N)
    (hcop : ∀ t : Nat, 1 ≤ t → t ≤ m → Nat.Coprime t N)
    (E : Fin N → Bool) (hfree : IsNonzeroStepAPFree N hN m E) :
    ((N : Int) ^ 2 * cardSubset N E ^ (m + 1) - (N : Int) ^ (m + 1) * cardSubset N E) ^ (2 ^ m) ≤
    ((m + 1 : Nat) : Int) ^ (2 ^ m) *
    (N : Int) ^ (m * 2 ^ m + (2 ^ (m + 1) - (m + 1))) *
    gowersNormPow N m (balancedInd N E) := by
  have hdev := apCount_deviation_gowers_all_k N hN m hNm hcop E
  rw [apCount_eq_cardSubset_of_apFree N hN m E hfree] at hdev
  have heven : ∀ (a : Int) (k : Nat), 1 ≤ k → (-a) ^ (2 ^ k) = a ^ (2 ^ k) := by
    intro a k hk
    cases k with
    | zero => omega
    | succ k' =>
      rw [Nat.pow_succ, Nat.mul_comm, Int.pow_mul, Int.pow_mul]
      have hsq : (-a) ^ 2 = a ^ 2 := by rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [hsq]
  have hneg : ((N : Int) ^ 2 * cardSubset N E ^ (m + 1) - (N : Int) ^ (m + 1) * cardSubset N E) =
              -(((N : Int) ^ (m + 1) * cardSubset N E - (N : Int) ^ 2 * cardSubset N E ^ (m + 1))) := by
    omega
  rw [hneg, heven _ m hm]
  exact hdev

/-- **COROLLARY 3D — `k = 5` COPRIME-TO-6 `U^4` DEVIATION & 5-AP-FREE LOWER BOUND**:
    Holds for EVERY `N > 4` with `Nat.Coprime 6 N` (all primes `p ≥ 7` AND all composite moduli
    coprime to `6`, e.g. `25, 35, 49, ...`) — strictly subsuming `open-math-agents` PR `#123695` / `#90508`! -/
theorem k5_coprime6_gvn_telescoping_corollary (N : Nat) (hN : 4 < N) (hcop6 : Nat.Coprime 6 N)
    (E : Fin N → Bool) (hfree : IsNonzeroStepAPFree N (by omega) 4 E) :
    ((N : Int) ^ 2 * cardSubset N E ^ 5 - (N : Int) ^ 5 * cardSubset N E) ^ 16 ≤
    (5 : Int) ^ 16 * (N : Int) ^ 91 * gowersNormPow N 4 (balancedInd N E) := by
  have hcop : ∀ t : Nat, 1 ≤ t → t ≤ 4 → Nat.Coprime t N := by
    have h2 : Nat.Coprime 2 N := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) hcop6
    have h3 : Nat.Coprime 3 N := Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) hcop6
    have h4 : Nat.Coprime 4 N := by
      have : 4 = 2 * 2 := rfl
      rw [this]; exact Nat.Coprime.mul_left h2 h2
    intro t ht1 ht4
    match t with
    | 1 => exact Nat.coprime_one_left N
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 0 | _ + 5 => omega
  exact kap_free_gowers_lower_bound_all_k N (by omega) 4 (by decide) hN hcop E hfree

/-- **COROLLARY 3E — `k = 5`, PRIME `p ≥ 7` `U^4` SPECIALIZATION**:
    Direct prime-field specialization matching and strictly extending `open-math-agents` PR `#123695` / `#90508`
    to full 5-AP-free indicator telescoping in zero-Mathlib Lean 4! -/
theorem k5_prime_ge7_gvn_telescoping_corollary (p : Nat) (hp : IsPrime p) (hp7 : 7 ≤ p)
    (E : Fin p → Bool) (hfree : IsNonzeroStepAPFree p (by omega) 4 E) :
    ((p : Int) ^ 2 * cardSubset p E ^ 5 - (p : Int) ^ 5 * cardSubset p E) ^ 16 ≤
    (5 : Int) ^ 16 * (p : Int) ^ 91 * gowersNormPow p 4 (balancedInd p E) := by
  have hcop_lt : ∀ a : Nat, 1 ≤ a → a < p → Nat.Coprime a p := by
    intro a ha1 hap
    unfold Nat.Coprime
    have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
    have hda : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    have hle : Nat.gcd a p ≤ a := Nat.le_of_dvd (by omega) hda
    rcases hp.2 (Nat.gcd a p) hd with h1 | hp_eq
    · exact h1
    · omega
  exact k5_coprime6_gvn_telescoping_corollary p (by omega) (hcop_lt 6 (by decide) (by omega)) E hfree

end CosetDerangementZ6.AllKAllSlotGvN
