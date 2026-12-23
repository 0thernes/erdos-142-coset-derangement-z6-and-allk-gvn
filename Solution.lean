/-
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Licensed under Apache-2.0.
Palomar Solution — zero-sorry, zero-native_decide, zero-Mathlib machine-checked proofs
discharging every single target theorem of `Challenge.lean`.
-/
import CosetDerangementZ6

namespace Challenge

open CosetDerangementZ6.FpSliceRank
open CosetDerangementZ6.BlockDerangement
open CosetDerangementZ6.Z6AsymmetricBound
open CosetDerangementZ6.ExactRationalBases
open CosetDerangementZ6.ComplementCapAndExtremals
open CosetDerangementZ6.AllKAllSlotGvN
open CosetDerangementZ6.NonVacuityAndControls

theorem target_r4_z6_explicit_562 (n : Nat) (hn : 1 ≤ n) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 4 A) :
    cardZMod 6 n A * 50 ^ n ≤ 4 * 281 ^ n + 150 ^ n ∧
    cardZMod 6 n A * 50 ^ n ≤ 5 * 281 ^ n :=
  r4_z6_explicit_562 n hn A hfree

theorem target_r5_z6_explicit_570 (n : Nat) (hn : 1 ≤ n) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 5 A) :
    cardZMod 6 n A * 10 ^ n ≤ 4 * 57 ^ n + 30 ^ n ∧
    cardZMod 6 n A * 10 ^ n ≤ 5 * 57 ^ n :=
  r5_z6_explicit_570 n hn A hfree

theorem target_r6_z6_explicit_elementary_575 (n : Nat) (hn : 1 ≤ n) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 6 A) :
    cardZMod 6 n A * 4 ^ n ≤ 4 * 23 ^ n + 12 ^ n ∧
    cardZMod 6 n A * 4 ^ n ≤ 5 * 23 ^ n :=
  r6_z6_explicit_elementary_575 n hn A hfree

theorem target_r4_unbalanced_explicit_281 (M n : Nat) (hn : 1 ≤ n)
    (A : Fin M → (Fin n → Fin 3) → Bool)
    (hfree : Block4APFree M (ceilBlockSize 47 44 n) n A) :
    (listA M 3 n A).length * 100 ^ n ≤ 4 * M * 281 ^ n + 300 ^ n :=
  r4_unbalanced_explicit_281 M n hn A hfree

theorem target_r5_unbalanced_explicit_285 (M n : Nat) (hn : 1 ≤ n)
    (A : Fin M → (Fin n → Fin 3) → Bool)
    (hfree : Block5APFree M (ceilBlockSize 20 19 n) n A) :
    (listA M 3 n A).length * 20 ^ n ≤ 4 * M * 57 ^ n + 60 ^ n :=
  r5_unbalanced_explicit_285 M n hn A hfree

theorem target_r4_z6t_explicit_562 (t n : Nat) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (A : ZModVec (6 * t) n → Bool) (hfree : IsProperKAPFree (by omega) 4 A) :
    cardZMod (6 * t) n A * 50 ^ n ≤ 5 * (281 * t) ^ n :=
  r4_z6t_explicit_562 t n ht hn A hfree

theorem target_r5_z6t_explicit_570 (t n : Nat) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (A : ZModVec (6 * t) n → Bool) (hfree : IsProperKAPFree (by omega) 5 A) :
    cardZMod (6 * t) n A * 10 ^ n ≤ 5 * (57 * t) ^ n :=
  r5_z6t_explicit_570 t n ht hn A hfree

theorem target_r6_z6t_explicit_575 (t n : Nat) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (A : ZModVec (6 * t) n → Bool) (hfree : IsProperKAPFree (by omega) 6 A) :
    cardZMod (6 * t) n A * 4 ^ n ≤ 5 * (23 * t) ^ n :=
  r6_z6t_explicit_575 t n ht hn A hfree

theorem target_nonabelian_group_f3_r4 {M L n d₁ d₂ d₃ : Nat}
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
      (M * (L - 1)) * M_p 3 n d₁ + M * M_p 3 n d₂ + M * M_p 3 n d₃ :=
  nonabelian_group_f3_r4_asymmetric_bound hL hdeg G A hfree

theorem target_oddPrime_p5_explicit_920 (n : Nat) (hn : 1 ≤ n)
    (A : Fin (2 ^ n) → (Fin n → Fin 5) → Bool)
    (hfree : BlockOddStep3APFree 5 (2 ^ n) (ceilBlockSize 12 11 n) n isPrime_5 A) :
    (listA (2 ^ n) 5 n A).length * 5 ^ n ≤ 4 * 46 ^ n + 25 ^ n ∧
    (listA (2 ^ n) 5 n A).length * 5 ^ n ≤ 5 * 46 ^ n :=
  oddPrime_p5_explicit_920 n hn A hfree

theorem target_oddPrime_p7_explicit_1280 (n : Nat) (hn : 1 ≤ n)
    (A : Fin (2 ^ n) → (Fin n → Fin 7) → Bool)
    (hfree : BlockOddStep3APFree 7 (2 ^ n) (ceilBlockSize 10 9 n) n isPrime_7 A) :
    (listA (2 ^ n) 7 n A).length * 5 ^ n ≤ 4 * 64 ^ n + 35 ^ n ∧
    (listA (2 ^ n) 7 n A).length * 5 ^ n ≤ 5 * 64 ^ n :=
  oddPrime_p7_explicit_1280 n hn A hfree

theorem target_strict_improvement_pach_palincza :
    281 * 1000 < 5709 * 50 ∧
    57 * 1000 < 5709 * 10 ∧
    (6 ^ 100 * 50 ^ 100 * 5709 ^ 131 > 6 ^ 131 * 1000 ^ 131 * 281 ^ 100) :=
  strict_improvement_over_pach_palincza_2022

theorem target_complement_cap_lower_bound (n : Nat) (hn : 1 ≤ n) (C : (Fin n → Fin 3) → Bool)
    (hcap : IsCapSet n C) :
    IsProperKAPFree (by decide) 4 (compCapZ6 n C) ∧
    cardZMod 6 n (compCapZ6 n C) = (2 ^ n - 2) * cardF3 n C + 3 ^ n :=
  complement_cap_lower_bound n hn C hcap

theorem target_two_fiber_pigeonhole_and_superhalf (n : Nat) (A : ZModVec 6 n → Bool)
    (hfree : IsProperKAPFree (by decide) 4 A) :
    (∀ (r s : Fin (2 ^ n)) (a₀ : Fin n → Fin 3),
      r ≠ s → A (crt6From n (r, a₀)) = true → A (crt6From n (s, a₀)) = true →
      cardF3 n (fun a => A (crt6From n (r, a))) + cardF3 n (fun a => A (crt6From n (s, a))) ≤ 3 ^ n + 1) ∧
    (∀ r s : Fin (2 ^ n),
      3 ^ n + 1 < 2 * cardF3 n (fun a => A (crt6From n (r, a))) →
      3 ^ n + 1 < 2 * cardF3 n (fun a => A (crt6From n (s, a))) → r = s) :=
  ⟨fun r s a₀ hrs hr hs => two_fiber_sum_le_3n_plus_1 n A hfree r s hrs a₀ hr hs,
   fun r s hr hs => at_most_one_superhalf_fiber_z6 n A hfree r s hr hs⟩

theorem target_exact_1d_and_2d_extremals :
    ((∃ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 4 A ∧ cardZMod 6 1 A = 4) ∧
     (∀ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 4 A → cardZMod 6 1 A ≤ 4)) ∧
    ((∃ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 5 A ∧ cardZMod 6 1 A = 4) ∧
     (∀ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 5 A → cardZMod 6 1 A ≤ 4)) ∧
    ((∃ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 6 A ∧ cardZMod 6 1 A = 5) ∧
     (∀ A : ZModVec 6 1 → Bool, IsProperKAPFree (by decide) 6 A → cardZMod 6 1 A ≤ 5)) ∧
    ((∃ A : ZModVec 6 2 → Bool, IsProperKAPFree (by decide) 5 A ∧ cardZMod 6 2 A = 19) ∧
     (∀ A : ZModVec 6 2 → Bool, IsProperKAPFree (by decide) 5 A → cardZMod 6 2 A ≤ 19)) ∧
    ((∃ A : ZModVec 6 2 → Bool, IsProperKAPFree (by decide) 6 A ∧ cardZMod 6 2 A = 25) ∧
     (∀ A : ZModVec 6 2 → Bool, IsProperKAPFree (by decide) 6 A → cardZMod 6 2 A ≤ 25)) :=
  ⟨r4_z6_1_exact, r5_z6_1_exact, r6_z6_1_exact, r5_z6_sq_exact, r6_z6_sq_exact⟩

theorem target_generalized_von_neumann_all_k_all_slot (N : Nat) (hN : 0 < N) (m : Nat) (hNm : m < N)
    (hcop : ∀ t : Nat, 1 ≤ t → t ≤ m → Nat.Coprime t N)
    (B : Int) (hB : 0 ≤ B)
    (fs : Fin (m + 1) → Fin N → Int)
    (i : Fin (m + 1))
    (hbd : ∀ j : Fin (m + 1), j ≠ i → ∀ x : Fin N, fs j x ^ 2 ≤ B ^ 2) :
    (apForm N hN m fs) ^ (2 ^ m) ≤
    B ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
    gowersNormPow N m (fs i) :=
  generalized_von_neumann_all_k_all_slot N hN m hNm hcop B hB fs i hbd

theorem target_kap_free_gowers_lower_bound_all_k (N : Nat) (hN : 0 < N) (m : Nat) (hm : 1 ≤ m) (hNm : m < N)
    (hcop : ∀ t : Nat, 1 ≤ t → t ≤ m → Nat.Coprime t N)
    (E : Fin N → Bool) (hfree : IsNonzeroStepAPFree N hN m E) :
    ((N : Int) ^ 2 * cardSubset N E ^ (m + 1) - (N : Int) ^ (m + 1) * cardSubset N E) ^ (2 ^ m) ≤
    ((m + 1 : Nat) : Int) ^ (2 ^ m) *
    (N : Int) ^ (m * 2 ^ m + (2 ^ (m + 1) - (m + 1))) *
    gowersNormPow N m (balancedInd N E) :=
  kap_free_gowers_lower_bound_all_k N hN m hm hNm hcop E hfree

theorem target_k5_coprime6_and_prime7_corollaries :
    (∀ (N : Nat) (_ : 4 < N), Nat.Coprime 6 N →
      ∀ (E : Fin N → Bool), IsNonzeroStepAPFree N (by omega) 4 E →
        ((N : Int) ^ 2 * cardSubset N E ^ 5 - (N : Int) ^ 5 * cardSubset N E) ^ 16 ≤
        (5 : Int) ^ 16 * (N : Int) ^ 91 * gowersNormPow N 4 (balancedInd N E)) ∧
    (∀ (p : Nat), IsPrime p → (hp7 : 7 ≤ p) →
      ∀ (E : Fin p → Bool), IsNonzeroStepAPFree p (by omega) 4 E →
        ((p : Int) ^ 2 * cardSubset p E ^ 5 - (p : Int) ^ 5 * cardSubset p E) ^ 16 ≤
        (5 : Int) ^ 16 * (p : Int) ^ 91 * gowersNormPow p 4 (balancedInd p E)) :=
  ⟨fun N hN hcop6 E hfree => k5_coprime6_gvn_telescoping_corollary N hN hcop6 E hfree,
   fun p hp hp7 E hfree => k5_prime_ge7_gvn_telescoping_corollary p hp hp7 E hfree⟩

theorem target_nonvacuity_and_controls :
    (∀ n : Nat, IsProperKAPFree (by decide) 4 (singleFiberZero n) ∧ cardZMod 6 n (singleFiberZero n) = 3 ^ n) ∧
    (s3Blocks.mul ⟨2, by decide⟩ ⟨1, by decide⟩ ≠ s3Blocks.mul ⟨1, by decide⟩ ⟨2, by decide⟩) ∧
    (IsPrime 7 ∧ IsNonzeroStepAPFree 7 (by decide) 4 (smallPrefix4 7) ∧
      cardSubset 7 (smallPrefix4 7) = 4 ∧ 0 < gowersNormPow 7 4 (balancedInd 7 (smallPrefix4 7))) ∧
    (¬IsPrime 25 ∧ Nat.Coprime 6 25 ∧ IsNonzeroStepAPFree 25 (by decide) 4 (smallPrefix4 25) ∧
      cardSubset 25 (smallPrefix4 25) = 4 ∧ 0 < gowersNormPow 25 4 (balancedInd 25 (smallPrefix4 25))) ∧
    (∃ A3 : ZModVec 6 3 → Bool, IsProperKAPFree (by decide) 4 A3 ∧ cardZMod 6 3 A3 = 81) :=
  ⟨single_fiber_is_proper4APFree, s3_is_nonabelian, k5_prime7_nonvacuous, k5_composite25_nonvacuous, r4_z6_3_ge_81⟩

end Challenge
