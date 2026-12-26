/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.GowersNorm
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Roth's theorem in `(ℤ/4ℤ)ⁿ`

The proofs of the two bounds are promoted from an earlier FormalizedPapers formalization in
`FormalizedPapers.Combinatorics.Sanders2008.RothZ4.Main`. That formalization uses a
Croot–Lev–Pach-type polynomial-method bound and averages over random affine maps to obtain a
polynomial lower bound on the normalized progression count. This implies Sanders's
small-density bound. The count includes steps of order one or two.

The polynomial-method proof first bounds large parity fibers of a set with no progression
having distinct endpoints. Removing a start point for each such progression gives a counting
inequality for arbitrary sets. Averaging that inequality over affine pullbacks yields the
dimension-independent lower bound.
-/

open scoped BigOperators
open MathlibExt.Combinatorics.Additive.GowersNorm (apCountThree)

namespace AdditiveCombinatorics

private abbrev Z4Space (n : ℕ) := Fin n → ZMod 4

private def progressionPairs {G : Type*} [Fintype G] [Add G] [DecidableEq G]
    (A : Finset G) : Finset (G × G) :=
  Finset.univ.filter fun p => p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + (p.2 + p.2) ∈ A

private noncomputable abbrev progressionDensity {n : ℕ} (A : Finset (Z4Space n)) : ℝ :=
  (progressionPairs A).dens

private abbrev F₂ := ZMod 2

private def monomial {ι : Type*} (s : Finset ι) (x : ι → F₂) : F₂ :=
  ∏ i ∈ s, x i

private def polyEval {ι : Type*} [Fintype ι]
    (p : Finset ι → F₂) (x : ι → F₂) : F₂ :=
  ∑ s, p s * monomial s x

private lemma monomial_indicator {ι : Type*} [DecidableEq ι] (s t : Finset ι) :
    monomial s (fun i => if i ∈ t then 1 else 0) = if s ⊆ t then 1 else 0 := by
  classical
  by_cases h : s ⊆ t
  · simp only [ite_eq_left h, monomial]
    exact Finset.prod_eq_one fun i hi => ite_eq_left (h hi)
  · rw [ite_eq_right h, monomial, Finset.prod_eq_zero_iff]
    obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp h
    exact ⟨i, hi, ite_eq_right hit⟩

private lemma polyEval_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Finset ι → F₂) (t : Finset ι) :
    polyEval p (fun i => if i ∈ t then 1 else 0) = ∑ s ∈ t.powerset, p s := by
  classical
  simp only [polyEval, monomial_indicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp

private lemma polyEval_injective {ι : Type*} [Fintype ι]
    (p : Finset ι → F₂) (h : ∀ x, polyEval p x = 0) : p = 0 := by
  classical
  funext s
  change p s = 0
  induction s using Finset.strongInductionOn with | _ s ih =>
    have hs := h (fun i => if i ∈ s then 1 else 0)
    rw [polyEval_indicator] at hs
    rw [Finset.sum_eq_single s] at hs
    · exact hs
    · intro t ht hts
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ht, hts⟩)
    · simp

private lemma matrix_rank_add_le {K : Type*} [Field K] {ι κ : Type*}
    [Fintype κ] (M N : Matrix ι κ K) :
    (M + N).rank ≤ M.rank + N.rank := by
  rw [← Matrix.finrank_range_mulVecLin (M + N), ← Matrix.finrank_range_mulVecLin M,
    ← Matrix.finrank_range_mulVecLin N, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma monomial_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (x y : ι → F₂) :
    monomial s (x + y) =
      ∑ t ∈ s.powerset, monomial t x * monomial (s \ t) y := by
  exact Finset.prod_add x y s

private def lowSets (ι : Type*) [Fintype ι] (k : ℕ) : Finset (Finset ι) :=
  Finset.univ.filter fun s => s.card ≤ k

private lemma rank_le_span {K : Type*} [Field K] {I J T : Type*}
    [Finite I] [Fintype J] [Fintype T]
    (M : Matrix I J K) (v : T → (I → K))
    (h : ∀ j, (fun i => M i j) ∈ Submodule.span K (Set.range v)) :
    M.rank ≤ Fintype.card T := by
  have := Fintype.ofFinite I
  rw [← Matrix.finrank_span_range_col]
  exact (Submodule.finrank_mono (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact h j))).trans (finrank_range_le_card v)

private def leftPart {ι I J : Type*} [Fintype ι] [DecidableEq ι]
    (p : Finset ι → F₂) (k : ℕ) (X : I → ι → F₂) (Y : J → ι → F₂) :
    Matrix I J F₂ := fun i j =>
      ∑ s, ∑ t ∈ s.powerset.filter (fun t => t.card ≤ k),
        p s * monomial t (X i) * monomial (s \ t) (Y j)

private def rightPart {ι I J : Type*} [Fintype ι] [DecidableEq ι]
    (p : Finset ι → F₂) (k : ℕ) (X : I → ι → F₂) (Y : J → ι → F₂) :
    Matrix I J F₂ := fun i j =>
      ∑ s, ∑ t ∈ s.powerset.filter (fun t => ¬t.card ≤ k),
        p s * monomial t (X i) * monomial (s \ t) (Y j)

private lemma parts_eq {ι I J : Type*} [Fintype ι] [DecidableEq ι]
    (p : Finset ι → F₂) (k : ℕ) (X : I → ι → F₂) (Y : J → ι → F₂) :
    leftPart p k X Y + rightPart p k X Y =
      (fun i j => polyEval p (X i + Y j)) := by
  classical
  ext i j
  simp only [Matrix.add_apply, leftPart, rightPart, polyEval, monomial_add,
    Finset.mul_sum, mul_assoc]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private lemma rank_leftPart_le {ι I J : Type*} [Fintype ι] [DecidableEq ι]
    [Finite I] [Fintype J]
    (p : Finset ι → F₂) (k : ℕ) (X : I → ι → F₂) (Y : J → ι → F₂) :
    (leftPart p k X Y).rank ≤ (lowSets ι k).card := by
  have := Fintype.ofFinite I
  classical
  let v : (lowSets ι k) → I → F₂ := fun t i => monomial t.val (X i)
  have h := rank_le_span (leftPart p k X Y) v
  rw [Fintype.card_coe] at h
  apply h
  intro j
  change (fun i => ∑ s, ∑ t ∈ s.powerset.filter (fun t => t.card ≤ k),
    p s * monomial t (X i) * monomial (s \ t) (Y j)) ∈ _
  simp only [← Finset.sum_fn]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.sum_mem
  intro t ht
  have ht' : t ∈ lowSets ι k := by
    simpa [lowSets] using (Finset.mem_filter.mp ht).2
  have hv : v ⟨t, ht'⟩ ∈ Submodule.span F₂ (Set.range v) :=
    Submodule.subset_span ⟨⟨t, ht'⟩, rfl⟩
  convert (Submodule.smul_mem _ (p s * monomial (s \ t) (Y j)) hv) using 1
  ext i
  simp [v, mul_comm, mul_left_comm, mul_assoc]

private lemma rank_rightPart_le {ι I J : Type*} [Fintype ι] [DecidableEq ι]
    [Finite I] [Fintype J]
    (p : Finset ι → F₂) (k : ℕ) (X : I → ι → F₂) (Y : J → ι → F₂)
    (hp : ∀ s, 2 * k < s.card → p s = 0) :
    (rightPart p k X Y).rank ≤ (lowSets ι k).card := by
  have := Fintype.ofFinite I
  classical
  rw [← Matrix.rank_transpose]
  let v : (lowSets ι k) → J → F₂ := fun t j => monomial t.val (Y j)
  have h := rank_le_span (rightPart p k X Y).transpose v
  rw [Fintype.card_coe] at h
  apply h
  intro i
  change (fun j => ∑ s, ∑ t ∈ s.powerset.filter (fun t => ¬t.card ≤ k),
    p s * monomial t (X i) * monomial (s \ t) (Y j)) ∈ _
  simp only [← Finset.sum_fn]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.sum_mem
  intro t ht
  by_cases hs' : 2 * k < s.card
  · simpa only [hp s hs', zero_mul, Pi.zero_def] using
      (Submodule.zero_mem (Submodule.span F₂ (Set.range v)))
  · have ht' : s \ t ∈ lowSets ι k := by
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
      have hc := Finset.card_sdiff_of_subset hsub
      have hle := Finset.card_le_card hsub
      have htk := (Finset.mem_filter.mp ht).2
      simp only [lowSets, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hv : v ⟨s \ t, ht'⟩ ∈ Submodule.span F₂ (Set.range v) :=
      Submodule.subset_span ⟨⟨s \ t, ht'⟩, rfl⟩
    exact Submodule.smul_mem _ (p s * monomial t (X i)) hv

private lemma rank_polyEval_le {ι I J : Type*} [Fintype ι]
    [Finite I] [Fintype J]
    (p : Finset ι → F₂) (k : ℕ) (X : I → ι → F₂) (Y : J → ι → F₂)
    (hp : ∀ s, 2 * k < s.card → p s = 0) :
    (Matrix.of (fun i j => polyEval p (X i + Y j))).rank ≤
      2 * (lowSets ι k).card := by
  classical
  have := Fintype.ofFinite I
  rw [← parts_eq p k X Y]
  exact (matrix_rank_add_le (leftPart p k X Y) (rightPart p k X Y)).trans
    ((Nat.add_le_add (rank_leftPart_le p k X Y)
      (rank_rightPart_le p k X Y hp)).trans_eq (two_mul _).symm)

private lemma interpolation_card {ι : Type*} [Fintype ι]
    (B : Finset (ι → F₂)) (d : ℕ)
    (h : ∀ p : Finset ι → F₂,
      (∀ s, d < s.card → p s = 0) →
      (∀ x, x ∉ B → polyEval p x = 0) →
      ∀ x, x ∈ B → polyEval p x = 0) :
    B.card ≤ (Finset.univ.filter fun s : Finset ι => d < s.card).card := by
  classical
  let H := Finset.univ.filter fun s : Finset ι => d < s.card
  let C := Finset.univ \ B
  let L : (Finset ι → F₂) →ₗ[F₂] ((H → F₂) × (C → F₂)) :=
    { toFun := fun p => (fun s => p s.val, fun x => polyEval p x.val)
      map_add' := by intro p q; ext <;> simp [polyEval, add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a p; ext <;> simp [polyEval, mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    apply polyEval_injective
    intro x
    have hh : ∀ s, d < s.card → p s = 0 := by
      intro s hs
      have hsH : s ∈ H := by simp [H, hs]
      exact congr_fun (congr_arg Prod.fst hp) ⟨s, hsH⟩
    have hc : ∀ y, y ∉ B → polyEval p y = 0 := by
      intro y hy
      have hyC : y ∈ C := by simp [C, hy]
      exact congr_fun (congr_arg Prod.snd hp) ⟨y, hyC⟩
    by_cases hx : x ∈ B
    · exact h p hh hc x hx
    · exact hc x hx
  have hd := L.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Fintype.card_finset] at hd
  have hcard : C.card + B.card = 2 ^ Fintype.card ι := by
    simpa [C, Fintype.card_fun, ZMod.card] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  change B.card ≤ H.card
  omega

private def parityBit (z : ZMod 4) : F₂ := (z.val : F₂)

private def highBit (z : ZMod 4) : F₂ := (z.val / 2 : ℕ)

private def joinBit (b x : F₂) : ZMod 4 := (b.val : ZMod 4) + 2 * (x.val : ZMod 4)

private lemma parity_join (b x : F₂) : parityBit (joinBit b x) = b := by
  fin_cases b <;> fin_cases x <;> rfl

private lemma high_join (b x : F₂) : highBit (joinBit b x) = x := by
  fin_cases b <;> fin_cases x <;> rfl

private lemma join_split (z : ZMod 4) : joinBit (parityBit z) (highBit z) = z := by
  fin_cases z <;> rfl

private lemma join_sum (b x z y : F₂) :
    joinBit b x + joinBit b z = joinBit (b + x + z) y + joinBit (b + x + z) y := by
  fin_cases b <;> fin_cases x <;> fin_cases z <;> fin_cases y <;> rfl

private lemma bit_add_self (x : F₂) : x + x = 0 := by
  fin_cases x <;> rfl

private def join {n : ℕ} (b x : Fin n → F₂) : Z4Space n := fun i => joinBit (b i) (x i)

private def splitEquiv (n : ℕ) : Z4Space n ≃ ((Fin n → F₂) × (Fin n → F₂)) where
  toFun a := (fun i => parityBit (a i), fun i => highBit (a i))
  invFun p := join p.1 p.2
  left_inv a := by ext i; exact join_split (a i)
  right_inv p := by
    apply Prod.ext <;> ext i
    · exact parity_join _ _
    · exact high_join _ _

private lemma join_injective {n : ℕ} (b : Fin n → F₂) : Function.Injective (join b) := by
  intro x y h
  have h' := congr_arg (splitEquiv n) h
  exact congr_arg Prod.snd ((splitEquiv n).apply_symm_apply (b, x) |>.symm |>.trans
    (h'.trans ((splitEquiv n).apply_symm_apply (b, y))))

private def fibre {n : ℕ} (A : Finset (Z4Space n)) (b : Fin n → F₂) :
    Finset (Fin n → F₂) := Finset.univ.filter fun x => join b x ∈ A

private def properPairs {n : ℕ} (A : Finset (Z4Space n)) : Finset (Z4Space n × Z4Space n) :=
  Finset.univ.filter fun p => p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧
    p.1 + (p.2 + p.2) ∈ A ∧ p.2 + p.2 ≠ 0

private lemma endpoints_eq_of_properPairs_eq_empty {n : ℕ} {A : Finset (Z4Space n)}
    (hA : properPairs A = ∅) {a b c : Z4Space n} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (heq : a + c = b + b) : a = c := by
  by_contra hne
  have hc' : a + ((b - a) + (b - a)) = c := by
    apply add_left_cancel (a := a)
    calc
      a + (a + ((b - a) + (b - a))) = b + b := by abel
      _ = a + c := heq.symm
  have hnz : (b - a) + (b - a) ≠ 0 := by
    intro hzero
    rw [hzero, add_zero] at hc'
    exact hne hc'
  have hp : (a, b - a) ∈ properPairs A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ?_, ?_, hnz⟩
    · simpa only [add_sub_cancel] using hb
    · simpa only [hc'] using hc
  simp only [hA, Finset.notMem_empty] at hp

private lemma fibre_relation {n : ℕ} (A : Finset (Z4Space n)) (hA : properPairs A = ∅)
    {b x z y : Fin n → F₂} (hx : x ∈ fibre A b) (hz : z ∈ fibre A b)
    (hy : y ∈ fibre A (b + x + z)) : x = z := by
  apply join_injective b
  apply endpoints_eq_of_properPairs_eq_empty hA (Finset.mem_filter.mp hx).2
    (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
  ext i
  exact join_sum _ _ _ _

private lemma heavy_card {n : ℕ} (A : Finset (Z4Space n)) (hA : properPairs A = ∅) (k : ℕ) :
    (Finset.univ.filter fun b => 2 * (lowSets (Fin n) k).card < (fibre A b).card).card ≤
      (Finset.univ.filter fun s : Finset (Fin n) => 2 * k < s.card).card := by
  classical
  let B := Finset.univ.filter fun b => 2 * (lowSets (Fin n) k).card < (fibre A b).card
  change B.card ≤ _
  apply interpolation_card B (2 * k)
  intro p hp hout b hb
  by_contra hpb
  let F := fibre A b
  let M : Matrix F F F₂ := fun x z => polyEval p ((b + x.val) + z.val)
  have hoff : ∀ x z : F, x ≠ z → M x z = 0 := by
    intro x z hxz
    apply hout
    intro hu
    have hc : 0 < (fibre A (b + x.val + z.val)).card := by
      have := (Finset.mem_filter.mp hu).2
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hc
    have heq := fibre_relation A hA x.property z.property hy
    exact hxz (Subtype.ext heq)
  have hdiag : M = Matrix.diagonal (fun _ : F => polyEval p b) := by
    ext x z
    by_cases h : x = z
    · subst z
      simp only [Matrix.diagonal_apply_eq, M]
      congr 1
      ext i
      simp only [Pi.add_apply, add_assoc, bit_add_self, add_zero]
    · rw [Matrix.diagonal_apply_ne _ h]
      exact hoff x z h
  have hlow : M.rank ≤ 2 * (lowSets (Fin n) k).card :=
    rank_polyEval_le p k (fun x : F => b + x.val) (fun z : F => z.val) hp
  have hrank : M.rank = F.card := by
    rw [hdiag, Matrix.rank_diagonal]
    simp [hpb]
  have hb' := (Finset.mem_filter.mp hb).2
  rw [hrank] at hlow
  exact (Nat.not_lt_of_ge hlow) hb'

private lemma high_card_le_low (k : ℕ) :
    (Finset.univ.filter fun s : Finset (Fin (3 * k)) => 2 * k < s.card).card ≤
      (lowSets (Fin (3 * k)) k).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun s => sᶜ)
  · intro s hs
    have hc := Finset.card_le_univ s
    have hs' := (Finset.mem_filter.mp hs).2
    simp only [Fintype.card_fin] at hc
    change sᶜ ∈ lowSets (Fin (3 * k)) k
    simp only [lowSets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_compl, Fintype.card_fin]
    omega
  · intro s hs t ht h
    exact compl_injective h

private lemma card_eq_sum_fibre {n : ℕ} (A : Finset (Z4Space n)) :
    A.card = ∑ b, (fibre A b).card := by
  classical
  have h : A.card = (Finset.univ.filter fun p : (Fin n → F₂) × (Fin n → F₂) =>
      join p.1 p.2 ∈ A).card := by
    apply Finset.card_bij (fun a _ => splitEquiv n a)
    · intro a ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change (splitEquiv n).symm (splitEquiv n a) ∈ A
      simpa only [Equiv.symm_apply_apply] using ha
    · intro a ha b hb hab
      exact (splitEquiv n).injective hab
    · intro p hp
      exact ⟨(splitEquiv n).symm p, (Finset.mem_filter.mp hp).2,
        (splitEquiv n).apply_symm_apply p⟩
  rw [h]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, fibre,
    Fintype.sum_prod_type]

private lemma cap_card_le (k : ℕ) (A : Finset (Z4Space (3 * k))) (hA : properPairs A = ∅) :
    A.card ≤ 3 * 2 ^ (3 * k) * (lowSets (Fin (3 * k)) k).card := by
  classical
  let m := (lowSets (Fin (3 * k)) k).card
  let B := Finset.univ.filter fun b => 2 * m < (fibre A b).card
  have hB : B.card ≤ m := (heavy_card A hA k).trans (high_card_le_low k)
  have hpoint : ∀ b, (fibre A b).card ≤ (if b ∈ B then 2 ^ (3 * k) else 0) + 2 * m := by
    intro b
    by_cases hb : b ∈ B
    · rw [ite_eq_left hb]
      have hh : (fibre A b).card ≤ 2 ^ (3 * k) := by
        simpa [Fintype.card_fun, ZMod.card] using Finset.card_le_univ (fibre A b)
      omega
    · have hh : (fibre A b).card ≤ 2 * m := by
        simpa [B, not_lt] using hb
      simpa only [ite_eq_right hb, zero_add] using hh
  rw [card_eq_sum_fibre]
  calc
    _ ≤ ∑ b, ((if b ∈ B then 2 ^ (3 * k) else 0) + 2 * m) :=
      Finset.sum_le_sum fun b _ => hpoint b
    _ = B.card * 2 ^ (3 * k) + 2 ^ (3 * k) * (2 * m) := by
      simp [Finset.sum_add_distrib, ZMod.card]
    _ ≤ m * 2 ^ (3 * k) + 2 ^ (3 * k) * (2 * m) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hB) _
    _ = _ := by ring

private lemma low_card_bound (k : ℕ) :
    ((lowSets (Fin (3 * k)) k).card : ℝ) ≤ (27 / 4 : ℝ) ^ k := by
  classical
  have hweight : ((lowSets (Fin (3 * k)) k).card : ℝ) * (1 / 2 : ℝ) ^ k ≤
      (3 / 2 : ℝ) ^ (3 * k) := by
    calc
      _ = ∑ s ∈ lowSets (Fin (3 * k)) k, (1 / 2 : ℝ) ^ k := by simp
      _ ≤ ∑ s ∈ lowSets (Fin (3 * k)) k, (1 / 2 : ℝ) ^ s.card := by
        apply Finset.sum_le_sum
        intro s hs
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        exact (Finset.mem_filter.mp hs).2
      _ ≤ ∑ s : Finset (Fin (3 * k)), (1 / 2 : ℝ) ^ s.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
      _ = (3 / 2 : ℝ) ^ (3 * k) := by
        have h := Finset.prod_one_add (f := fun _ : Fin (3 * k) => (1 / 2 : ℝ)) Finset.univ
        simpa only [Finset.powerset_univ, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using h.symm
  have hid : (27 / 4 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (3 / 2 : ℝ) ^ (3 * k) := by
    rw [← mul_pow, pow_mul]
    norm_num
  rw [← hid] at hweight
  exact le_of_mul_le_mul_right hweight (by positivity)


private lemma remove_progressions {n : ℕ} (A : Finset (Z4Space n)) :
    ∃ B : Finset (Z4Space n), properPairs B = ∅ ∧ A.card ≤ B.card + (properPairs A).card := by
  classical
  let R := (properPairs A).image Prod.fst
  let B := A \ R
  have hR : R ⊆ A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hp).2.1
  refine ⟨B, ?_, ?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ha, hb, hc, hd⟩ := (Finset.mem_filter.mp hp).2
    have ha' := Finset.mem_sdiff.mp ha
    have hb' := (Finset.mem_sdiff.mp hb).1
    have hc' := (Finset.mem_sdiff.mp hc).1
    exact ha'.2 (Finset.mem_image.mpr
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.1, hb', hc', hd⟩, rfl⟩)
  · have hc : B.card + R.card = A.card := Finset.card_sdiff_add_card_eq_card hR
    have hr : R.card ≤ (properPairs A).card := Finset.card_image_le
    omega

private lemma all_card_le (k : ℕ) (A : Finset (Z4Space (3 * k))) :
    (A.card : ℝ) ≤ 3 * (27 / 32 : ℝ) ^ k * (Fintype.card (Z4Space (3 * k)) : ℝ) +
      ((properPairs A).card : ℝ) := by
  obtain ⟨B, hB, hcard⟩ := remove_progressions A
  have hb := cap_card_le k B hB
  have hb' : (B.card : ℝ) ≤ 3 * (2 : ℝ) ^ (3 * k) * (27 / 4 : ℝ) ^ k := by
    calc
      _ ≤ ((3 * 2 ^ (3 * k) * (lowSets (Fin (3 * k)) k).card : ℕ) : ℝ) := by exact_mod_cast hb
      _ = 3 * (2 : ℝ) ^ (3 * k) * ((lowSets (Fin (3 * k)) k).card : ℝ) := by norm_cast
      _ ≤ _ := mul_le_mul_of_nonneg_left (low_card_bound k) (by positivity)
  have heq : 3 * (2 : ℝ) ^ (3 * k) * (27 / 4 : ℝ) ^ k =
      3 * (27 / 32 : ℝ) ^ k * (Fintype.card (Z4Space (3 * k)) : ℝ) := by
    simp only [Z4Space, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_mul, pow_mul]
    calc
      _ = 3 * ((2 : ℝ) ^ 3 * (27 / 4)) ^ k := by rw [mul_pow]; ring
      _ = 3 * ((27 / 32 : ℝ) * 4 ^ 3) ^ k := by norm_num
      _ = _ := by rw [mul_pow]; ring
  have hc' : (A.card : ℝ) ≤ (B.card : ℝ) + ((properPairs A).card : ℝ) := by exact_mod_cast hcard
  rw [heq] at hb'
  linarith

private lemma expect_hom {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (g : H → ℝ) :
    (𝔼 x, g (f x)) = 𝔼 y, g y := by
  classical
  let c := (Finset.univ.filter fun x => f x = 0).card
  have hfib : ∀ y, (Finset.univ.filter fun x => f x = y).card = c := by
    intro y
    exact AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have hsum : ∀ q : H → ℝ, (∑ x, q (f x)) = (c : ℝ) * ∑ y, q y := by
    intro q
    rw [← Finset.sum_fiberwise Finset.univ f, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    calc
      _ = ∑ x ∈ Finset.univ.filter (fun x => f x = y), q y := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = _ := by simp [hfib]
  have hc : (0 : ℝ) < c := by
    have : 0 < c := Finset.card_pos.mpr ⟨0, by simp⟩
    exact_mod_cast this
  have hcard : (Fintype.card G : ℝ) = (c : ℝ) * Fintype.card H := by
    simpa using hsum (fun _ => 1)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum, hcard]
  exact mul_div_mul_left _ _ hc.ne'

private def linearValue {m n : ℕ} (x : Z4Space m) (V : Fin m → Z4Space n) : Z4Space n :=
  ∑ i, x i • V i

private lemma linearValue_add {m n : ℕ} (x y : Z4Space m) (V : Fin m → Z4Space n) :
    linearValue (x + y) V = linearValue x V + linearValue y V := by
  simp [linearValue, add_smul, Finset.sum_add_distrib]

private def linearValueHom {m n : ℕ} (x : Z4Space m) : (Fin m → Z4Space n) →+ Z4Space n where
  toFun := linearValue x
  map_zero' := by simp [linearValue]
  map_add' V W := by simp [linearValue, smul_add, Finset.sum_add_distrib]

private lemma isUnit_of_double_ne_zero (x : ZMod 4) (hx : x + x ≠ 0) : IsUnit x := by
  fin_cases x
  · exact (hx rfl).elim
  · exact isUnit_one
  · exact (hx rfl).elim
  · change IsUnit (-1 : ZMod 4)
    exact isUnit_neg_one

private lemma linearValue_surjective {m n : ℕ} (d : Z4Space m) (hd : d + d ≠ 0) :
    Function.Surjective (linearValueHom (n := n) d) := by
  classical
  have hi : ∃ i, d i + d i ≠ 0 := by
    by_contra h
    push Not at h
    apply hd
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hi
  obtain ⟨u, hu⟩ := isUnit_of_double_ne_zero (d i) hi
  intro y
  refine ⟨Pi.single i ((↑(u⁻¹) : ZMod 4) • y), ?_⟩
  change ∑ j, d j • Pi.single i ((↑(u⁻¹) : ZMod 4) • y) j = y
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, ← hu, smul_smul, Units.mul_inv, one_smul]
  · intro j hj hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private abbrev Params (m n : ℕ) := Z4Space n × (Fin m → Z4Space n)

private def affine {m n : ℕ} (p : Params m n) (x : Z4Space m) : Z4Space n :=
  p.1 + linearValue x p.2

private def pairHom {m n : ℕ} (x d : Z4Space m) : Params m n →+ (Z4Space n × Z4Space n) where
  toFun p := (affine p x, linearValue d p.2)
  map_zero' := by simp [affine, linearValue]
  map_add' p q := by
    apply Prod.ext
    · change (p.1 + q.1) + linearValue x (p.2 + q.2) =
        (p.1 + linearValue x p.2) + (q.1 + linearValue x q.2)
      have hV := (linearValueHom x).map_add p.2 q.2
      change linearValue x (p.2 + q.2) = linearValue x p.2 + linearValue x q.2 at hV
      rw [hV]
      abel
    · exact (linearValueHom d).map_add _ _

private lemma pairHom_surjective {m n : ℕ} (x d : Z4Space m) (hd : d + d ≠ 0) :
    Function.Surjective (pairHom (n := n) x d) := by
  intro z
  obtain ⟨V, hV⟩ := linearValue_surjective (n := n) d hd z.2
  refine ⟨(z.1 - linearValue x V, V), ?_⟩
  apply Prod.ext
  · exact sub_add_cancel _ _
  · exact hV

private def pointHom {m n : ℕ} (x : Z4Space m) : Params m n →+ Z4Space n :=
  (AddMonoidHom.fst _ _).comp (pairHom x 0)

private lemma pointHom_surjective {m n : ℕ} (x : Z4Space m) :
    Function.Surjective (pointHom (n := n) x) := by
  intro z
  refine ⟨(z, 0), ?_⟩
  change z + linearValue x 0 = z
  simp [linearValue]

private lemma affine_add {m n : ℕ} (p : Params m n) (x d : Z4Space m) :
    affine p (x + d) = affine p x + linearValue d p.2 := by
  simp only [affine, linearValue_add, add_assoc]

private def pullback {m n : ℕ} (A : Finset (Z4Space n)) (p : Params m n) :
    Finset (Z4Space m) := Finset.univ.filter fun x => affine p x ∈ A

private def indicator {n : ℕ} (A : Finset (Z4Space n)) (x : Z4Space n) : ℝ :=
  if x ∈ A then 1 else 0

private def progressionIndicator {n : ℕ} (A : Finset (Z4Space n))
    (p : Z4Space n × Z4Space n) : ℝ :=
  if p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + (p.2 + p.2) ∈ A then 1 else 0

private lemma density_eq_expect {n : ℕ} (A : Finset (Z4Space n)) :
    (A.dens : ℝ) = 𝔼 x, indicator A x := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [Finset.dens, indicator]

private lemma progressionDensity_eq_expect {n : ℕ} (A : Finset (Z4Space n)) :
    progressionDensity A = 𝔼 p, progressionIndicator A p := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [progressionDensity, progressionPairs, progressionIndicator, Finset.dens,
    NNRat.cast_div, NNRat.cast_natCast, Finset.sum_boole]

private lemma progressionDensity_nonneg {n : ℕ} (A : Finset (Z4Space n)) :
    0 ≤ progressionDensity A := by
  exact NNRat.cast_nonneg _

private lemma density_le_one {n : ℕ} (A : Finset (Z4Space n)) : (A.dens : ℝ) ≤ 1 := by
  simpa only [NNRat.cast_one] using
    (NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_one (s := A))

private lemma mean_pullback_card {m n : ℕ} (A : Finset (Z4Space n)) :
    (𝔼 p : Params m n, ((pullback A p).card : ℝ)) =
      (Fintype.card (Z4Space m) : ℝ) * (A.dens : ℝ) := by
  classical
  have hp : ∀ p : Params m n, ((pullback A p).card : ℝ) =
      ∑ x : Z4Space m, indicator A (affine p x) := by
    intro p
    simp [pullback, indicator]
  simp_rw [hp]
  rw [Finset.expect_sum_comm]
  have he : ∀ x : Z4Space m, (𝔼 p : Params m n, indicator A (affine p x)) = (A.dens : ℝ) := by
    intro x
    exact (expect_hom (pointHom x) (pointHom_surjective x) (indicator A)).trans
      (density_eq_expect A).symm
  simp_rw [he]
  simp

private lemma mean_pullback_proper_le {m n : ℕ} (A : Finset (Z4Space n)) :
    (𝔼 p : Params m n, ((properPairs (pullback A p)).card : ℝ)) ≤
      (Fintype.card (Z4Space m) : ℝ) ^ 2 * progressionDensity A := by
  classical
  let Q : Finset (Z4Space m × Z4Space m) :=
    Finset.univ.filter fun q => q.2 + q.2 ≠ 0
  have hp : ∀ p : Params m n, ((properPairs (pullback A p)).card : ℝ) =
      ∑ q ∈ Q, progressionIndicator A (pairHom q.1 q.2 p) := by
    intro p
    simp only [properPairs, Nat.cast_sum, Finset.card_filter, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Q, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [pullback, Finset.mem_filter, Finset.mem_univ, true_and,
      progressionIndicator, pairHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      affine_add, linearValue_add]
    by_cases hq' : q.2 + q.2 = 0
    · simp [hq']
    · simp [hq']; rfl
  simp_rw [hp]
  rw [Finset.expect_sum_comm]
  have he : ∀ q ∈ Q, (𝔼 p : Params m n,
      progressionIndicator A (pairHom q.1 q.2 p)) = progressionDensity A := by
    intro q hq
    exact (expect_hom (pairHom q.1 q.2)
      (pairHom_surjective q.1 q.2 (Finset.mem_filter.mp hq).2) (progressionIndicator A)).trans
        (progressionDensity_eq_expect A).symm
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (progressionDensity_nonneg A)
  have hQ : Q.card ≤ Fintype.card (Z4Space m × Z4Space m) := Finset.card_le_univ _
  have hQ' : (Q.card : ℝ) ≤ (Fintype.card (Z4Space m) : ℝ) ^ 2 := by
    simpa only [Fintype.card_prod, Nat.cast_mul, pow_two] using
      (Nat.cast_le (α := ℝ)).mpr hQ
  exact hQ'

private lemma density_count_bound {n : ℕ} (A : Finset (Z4Space n)) (k : ℕ) :
    (A.dens : ℝ) ≤ 3 * (27 / 32 : ℝ) ^ k + (64 : ℝ) ^ k * progressionDensity A := by
  let N : ℝ := Fintype.card (Z4Space (3 * k))
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hmean := Finset.expect_le_expect (s := (Finset.univ : Finset (Params (3 * k) n)))
    (fun p _ => all_card_le k (pullback A p))
  rw [mean_pullback_card, Finset.expect_add_distrib, Fintype.expect_const] at hmean
  have hprop := mean_pullback_proper_le (m := 3 * k) A
  have h : N * (A.dens : ℝ) ≤ 3 * (27 / 32 : ℝ) ^ k * N + N ^ 2 * progressionDensity A := by
    dsimp [N]
    linarith
  have hh : (A.dens : ℝ) ≤ 3 * (27 / 32 : ℝ) ^ k + N * progressionDensity A := by
    apply le_of_mul_le_mul_left (a := N) _ hN
    nlinarith only [h]
  have hN' : N = (64 : ℝ) ^ k := by
    simp [N, Z4Space, ZMod.card, pow_mul]
  simpa only [hN'] using hh

private lemma exponential_count_bound {n : ℕ} (A : Finset (Z4Space n))
    (hα : 0 < (A.dens : ℝ)) :
    Real.exp (- (8192 * (1 + Real.log ((A.dens : ℝ))⁻¹))) ≤ progressionDensity A := by
  let α := (A.dens : ℝ)
  have hα' : 0 < α := hα
  have hα₁ : α ≤ 1 := density_le_one A
  have hL : 0 ≤ Real.log α⁻¹ := Real.log_nonneg ((one_le_inv₀ hα').mpr hα₁)
  obtain ⟨m, hm₁, hm₂⟩ := exists_nat_pow_near_of_lt_one
    (by positivity : (0 : ℝ) < α / 6) (by linarith : α / 6 ≤ 1)
    (by norm_num : (0 : ℝ) < 27 / 32) (by norm_num : (27 / 32 : ℝ) < 1)
  have hm_log := Real.log_le_log (by positivity : (0 : ℝ) < α / 6) hm₂
  rw [Real.log_div hα'.ne' (by norm_num), Real.log_pow] at hm_log
  have hq : Real.log (27 / 32 : ℝ) ≤ -(1 / 8 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 27 / 32)
    linarith
  have h6 : Real.log (6 : ℝ) ≤ 5 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm : (m : ℝ) ≤ 8 * (Real.log α⁻¹ + 5) := by
    have hmul := mul_le_mul_of_nonneg_left hq hm_nonneg
    rw [Real.log_inv]
    nlinarith
  have hk : ((m + 1 : ℕ) : ℝ) ≤ 64 * (1 + Real.log α⁻¹) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hcount := density_count_bound A (m + 1)
  have hhalf : α / 2 ≤ (64 : ℝ) ^ (m + 1) * progressionDensity A := by
    change α ≤ _ at hcount
    linarith
  have hlower : α / (2 * (64 : ℝ) ^ (m + 1)) ≤ progressionDensity A := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hhalf]
  have h64 : Real.log (64 : ℝ) ≤ 64 := Real.log_le_self (by norm_num)
  have h2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hk0 : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
  have hpowlog : ((m + 1 : ℕ) : ℝ) * Real.log 64 ≤
      4096 * (1 + Real.log α⁻¹) := by
    have hh := mul_le_mul_of_nonneg_left h64 hk0
    nlinarith only [hh, hk]
  have hlog : -(8192 * (1 + Real.log α⁻¹)) ≤
      Real.log (α / (2 * (64 : ℝ) ^ (m + 1))) := by
    rw [Real.log_div hα'.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    have hlinv := Real.log_inv α
    linarith
  have he : Real.exp (-(8192 * (1 + Real.log α⁻¹))) ≤ α / (2 * (64 : ℝ) ^ (m + 1)) :=
    (Real.le_log_iff_exp_le (by positivity)).mp hlog
  exact he.trans hlower

private noncomputable def truncatedLog (x : ℝ) : ℝ := max 1 (Real.log x)

private lemma logarithmic_shape_bound (α : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) :
    1 + Real.log α⁻¹ ≤
      8 * (α⁻¹ * (truncatedLog α⁻¹) ^ (-(1 / 6 : ℝ)) *
        (truncatedLog (truncatedLog α⁻¹)) ^ (5 / 3 : ℝ)) := by
  let x := α⁻¹
  let t := truncatedLog x
  have hx : 1 ≤ x := (one_le_inv₀ hα).mpr hα₁
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have ht : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htL : Real.log x ≤ t := le_max_right _ _
  have hs : t ≤ 2 * x ^ (1 / 2 : ℝ) := by
    apply max_le
    · have hh : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
      linarith
    · have hh := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 2)
      convert hh using 1
      ring
  have hsquare : t ^ (2 : ℝ) ≤ 4 * x := by
    rw [Real.rpow_two]
    have hxhalf0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hsq : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    nlinarith
  have hpow : t ^ (7 / 6 : ℝ) ≤ 4 * x :=
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (7 / 6 : ℝ) ≤ 2)).trans hsquare
  have hneg0 : 0 ≤ t ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg ht0.le _
  have htbound : t ≤ 4 * (x * t ^ (-(1 / 6 : ℝ))) := by
    have hh := mul_le_mul_of_nonneg_right hpow hneg0
    rw [← Real.rpow_add ht0] at hh
    norm_num at hh
    nlinarith only [hh]
  have houter : 1 ≤ (truncatedLog t) ^ (5 / 3 : ℝ) :=
    Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hcore0 : 0 ≤ x * t ^ (-(1 / 6 : ℝ)) := mul_nonneg hx0.le hneg0
  have hcore : x * t ^ (-(1 / 6 : ℝ)) ≤
      x * t ^ (-(1 / 6 : ℝ)) * (truncatedLog t) ^ (5 / 3 : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left houter hcore0
  change 1 + Real.log x ≤ 8 * (x * t ^ (-(1 / 6 : ℝ)) * (truncatedLog t) ^ (5 / 3 : ℝ))
  linarith


private lemma re_apCountThree_indicator {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A : Finset G) :
    let f := (A : Set G).indicator (fun _ => (1 : ℂ))
    (apCountThree f f f).re = ((progressionPairs A).dens : ℝ) := by
  dsimp only
  rw [apCountThree, ← Finset.expect_product', Finset.univ_product_univ]
  let f := (A : Set G).indicator (fun _ => (1 : ℂ))
  have h (p : G × G) :
      f p.1 * f (p.1 + p.2) * f (p.1 + 2 • p.2) =
        if p ∈ progressionPairs A then (1 : ℂ) else 0 := by
    simp only [f, Set.indicator_apply, Finset.mem_coe, two_nsmul,
      progressionPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp_all
  change (𝔼 p : G × G, f p.1 * f (p.1 + p.2) * f (p.1 + 2 • p.2)).re = _
  simp_rw [h]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re]

/-- The normalized count of ordered three-term progressions in a nonempty subset of
`(ℤ/4ℤ)ⁿ` is at least `exp (-8192 * (1 + log α⁻¹))`, where `α` is the density of the subset.
The count includes progressions with coinciding endpoints.

The formalization proves this stronger bound by affine averaging and the polynomial method of
E. Croot, V. F. Lev and P. P. Pach, *Progression-free sets in `ℤ₄ⁿ` are exponentially small*,
Ann. of Math. 185 (2017), 331–337, arXiv:1605.01506. -/
public theorem exp_log_inv_dens_le_re_apCountThree_zmod_four {n : ℕ}
    (A : Finset (Fin n → ZMod 4)) (hA : A.Nonempty) :
    let f := (A : Set (Fin n → ZMod 4)).indicator (fun _ => (1 : ℂ))
    Real.exp (-(8192 * (1 + Real.log (A.dens : ℝ)⁻¹))) ≤ (apCountThree f f f).re := by
  dsimp only
  rw [re_apCountThree_indicator]
  exact exponential_count_bound A (NNRat.cast_pos.mpr (Finset.dens_pos.mpr hA))

/-- Theorem 3.4 of Tom Sanders, *Roth's theorem in `Z_4^n`*, arXiv:0807.5101v2.
For absolute positive constants `C` and `α₀`,
a subset of density `0 < α ≤ α₀` has normalized three-term progression count at least
`exp (-C * α⁻¹ * (log α⁻¹) ^ (-1/6) * (log (log α⁻¹)) ^ (5/3))`.
The count includes progressions with coinciding endpoints. -/
public theorem exists_exp_le_re_apCountThree_zmod_four :
    ∃ C : ℝ, 0 < C ∧ ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ {n : ℕ} (A : Finset (Fin n → ZMod 4)),
        let α := (A.dens : ℝ)
        let f := (A : Set (Fin n → ZMod 4)).indicator (fun _ => (1 : ℂ))
        A.Nonempty → α ≤ α₀ →
        Real.exp (-(C * (α⁻¹ * (Real.log α⁻¹) ^ (-(1 / 6 : ℝ)) *
          (Real.log (Real.log α⁻¹)) ^ (5 / 3 : ℝ)))) ≤ (apCountThree f f f).re := by
  refine ⟨65536, by norm_num, Real.exp (-Real.exp 1), Real.exp_pos _, ?_⟩
  intro n A
  dsimp only
  intro hA hsmall
  have hα : 0 < (A.dens : ℝ) := NNRat.cast_pos.mpr (Finset.dens_pos.mpr hA)
  have hcount := exp_log_inv_dens_le_re_apCountThree_zmod_four A hA
  have hshape := logarithmic_shape_bound (A.dens : ℝ) hα (density_le_one A)
  have hlog : Real.exp 1 ≤ Real.log (A.dens : ℝ)⁻¹ := by
    have hh := Real.log_le_log hα hsmall
    rw [Real.log_exp] at hh
    rw [Real.log_inv]
    linarith
  have hlog₁ : 1 ≤ Real.log (A.dens : ℝ)⁻¹ :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hlog
  have hloglog₁ : 1 ≤ Real.log (Real.log (A.dens : ℝ)⁻¹) := by
    have hh := Real.log_le_log (Real.exp_pos 1) hlog
    simpa only [Real.log_exp] using hh
  simp only [truncatedLog, max_eq_right hlog₁, max_eq_right hloglog₁] at hshape
  apply le_trans _ hcount
  apply Real.exp_le_exp.mpr
  linarith

end AdditiveCombinatorics

namespace ThreeAPFree

/-- In a three-term-progression-free set, the normalized ordered progression count is
the density of the set divided by the group cardinality, since only zero steps contribute. -/
public theorem re_apCountThree_indicator {G : Type*} [Fintype G] [AddCommGroup G]
    {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    let f := (A : Set G).indicator (fun _ => (1 : ℂ))
    (apCountThree f f f).re = (A.dens : ℝ) / Fintype.card G := by
  classical
  dsimp only
  rw [AdditiveCombinatorics.re_apCountThree_indicator]
  have hcard : A.card = (AdditiveCombinatorics.progressionPairs A).card := by
    refine Finset.card_bij (fun x _ => (x, 0)) ?_ ?_ ?_
    · intro x hx
      simpa [AdditiveCombinatorics.progressionPairs] using hx
    · intro x _ y _ hxy
      exact congrArg Prod.fst hxy
    · intro p hp
      obtain ⟨hx, hy, hz⟩ := (Finset.mem_filter.mp hp).2
      have hd : p.2 = 0 := by simpa using (hA hx hy hz (by abel)).symm
      exact ⟨p.1, hx, Prod.ext rfl hd.symm⟩
  simp only [Finset.dens, ← hcard, NNRat.cast_div, NNRat.cast_natCast, Fintype.card_prod,
    NNRat.cast_mul, Nat.cast_mul, div_div]

end ThreeAPFree
