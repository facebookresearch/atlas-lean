/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn

import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Order of growth for closed words

`card_closedProfiles_isThetaPrime` proves `|p𝓠̄(n;S)| = Θ'(n ^ (|S| - |V(S)|))` for a
nonempty set `S` of allowed `(k + 1)`-grams over an alphabet with decidable equality whose
restricted de Bruijn graph `D(S)` is strongly connected.

The proof sandwiches closed-profile counts between positive and nonnegative integer solutions
of `A(S)`. It shows that `A(S)` has rational rank `|V(S)|`, then uses an integer kernel basis
to inject `(M + 1) ^ d` positive solutions along a positive period, where `d = |S| - |V(S)|`.
For the upper bound, `|S| - rank` determining coordinates bound the nonnegative solutions by
a finite coordinate box.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime

open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn

private theorem nonnegSolutions_coord_le {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (N : ℕ) {u : S → ℤ}
    (hu : u ∈ nonnegSolutions S N) (s : S) : u s ≤ N := by
  have hsum : ∑ t : S, u t = N := by
    have h := congrFun hu.1 (Sum.inl ())
    simpa [constraintMatrix, Matrix.fromRows_mulVec, Matrix.mulVec, dotProduct, rhs] using h
  calc
    u s ≤ ∑ t : S, u t := Finset.single_le_sum (fun t _ => hu.2 t) (Finset.mem_univ s)
    _ = N := hsum

private theorem nonnegSolutions_finite {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (N : ℕ) : (nonnegSolutions S N).Finite := by
  let box : Finset (S → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 (N : ℤ)
  refine box.finite_toSet.subset ?_
  intro u hu
  exact Fintype.mem_piFinset.mpr fun s =>
    Finset.mem_Icc.mpr ⟨hu.2 s, nonnegSolutions_coord_le S N hu s⟩

private theorem closedProfiles_ncard_sandwich {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hS : IsStronglyConnected S) {N : ℕ} (hN : 0 < N) :
    (posSolutions S N).ncard ≤ (closedProfiles S N).ncard ∧
      (closedProfiles S N).ncard ≤ (nonnegSolutions S N).ncard := by
  have hfinite := nonnegSolutions_finite S N
  have hclosed := closedProfiles_subset_nonnegSolutions S N
  exact ⟨Set.ncard_le_ncard (posSolutions_subset_closedProfiles S hS hN)
    (hfinite.subset hclosed), Set.ncard_le_ncard hclosed hfinite⟩

/-- **Adding one arc to a flow.** Let `S` be a finite set of `(k + 1)`-grams over an alphabet
`α` with decidable equality. For a nonnegative integer vector `u` on the arcs of `D(S)` and an
arc `s ∈ S`, the vector `u + Pi.single s 1` is nonnegative, and at every node `v` its incidence
balance is that of `u` plus `[Fin.tail s = v] - [Fin.init s = v]`. -/
private theorem add_single_arc {α : Type*} [DecidableEq α] {k : ℕ}
    {S : Finset (Fin (k + 1) → α)} {u : S → ℤ} (hu : 0 ≤ u) (s : S) :
    0 ≤ u + Pi.single s 1 ∧ ∀ v : nodes S,
      (incidence S).mulVec (u + Pi.single s 1) v = (incidence S).mulVec u v +
        ((if Fin.tail (s : Fin (k + 1) → α) = v then 1 else 0) -
          (if Fin.init (s : Fin (k + 1) → α) = v then 1 else 0)) := by
  refine ⟨add_nonneg hu (Pi.single_nonneg.mpr zero_le_one), fun v => ?_⟩
  rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single_one]
  rfl

private theorem pathFlow {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) {a b : Fin k → α}
    (hpath : Relation.ReflTransGen (Arc S) a b) :
    ∃ u : S → ℤ, 0 ≤ u ∧ ∀ v : nodes S,
      (incidence S).mulVec u v =
        (if b = v then 1 else 0) - (if a = v then 1 else 0) := by
  induction hpath with
  | refl => exact ⟨0, le_rfl, by simp⟩
  | @tail b c hpath harc ih =>
    obtain ⟨u, hu, hbal⟩ := ih
    obtain ⟨s, hs, hsrc, htgt⟩ := harc
    obtain ⟨hnn, hstep⟩ := add_single_arc hu ⟨s, hs⟩
    refine ⟨u + Pi.single ⟨s, hs⟩ 1, hnn, fun v => ?_⟩
    rw [hstep, hbal v, hsrc, htgt]
    ring
private theorem posSolutions_nonempty {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    ∃ L : ℕ, 0 < L ∧ (posSolutions S L).Nonempty := by
  have hflow : ∀ s : S, ∃ u : S → ℤ, 0 ≤ u ∧ 0 < u s ∧
      (incidence S).mulVec u = 0 := by
    intro s
    have hpre : Fin.init (s : Fin (k + 1) → α) ∈ nodes S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ s.2)
    have hpost : Fin.tail (s : Fin (k + 1) → α) ∈ nodes S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ s.2)
    obtain ⟨u, hu, hbal⟩ := pathFlow S (hS _ hpost _ hpre)
    obtain ⟨hnn, hstep⟩ := add_single_arc hu s
    refine ⟨u + Pi.single s 1, hnn, ?_, ?_⟩
    · have hn : (0 : ℤ) ≤ u s := hu s
      simpa using (by omega : 0 < u s + 1)
    · funext v
      rw [hstep, hbal v, Pi.zero_apply]
      ring
  choose u hu hpos hbal using hflow
  let w : S → ℤ := ∑ s : S, u s
  have hw : ∀ s, 0 < w s := by
    intro s
    have hle : u s s ≤ ∑ t : S, u t s :=
      Finset.single_le_sum (fun t _ => hu t s) (Finset.mem_univ s)
    simpa [w, Finset.sum_apply] using (hpos s).trans_le hle
  have hbalance : (incidence S).mulVec w = 0 := by
    simp [w, Matrix.mulVec_sum, hbal]
  have htot : 0 < ∑ s : S, w s := by
    obtain ⟨s, hs⟩ := hne
    exact Finset.sum_pos (fun s _ => hw s) ⟨⟨s, hs⟩, Finset.mem_univ _⟩
  refine ⟨(∑ s : S, w s).toNat, by omega, w, ?_, hw⟩
  ext i
  cases i with
  | inl i =>
    simpa [constraintMatrix, Matrix.mulVec, dotProduct, rhs] using le_of_lt htot
  | inr v =>
    simpa [constraintMatrix, Matrix.fromRows_mulVec, rhs] using congrFun hbalance v

/-- **Casting commutes with the constraint matrix.** Let `S` be a finite set of `(k + 1)`-grams
over an alphabet `α` with decidable equality. For every `u : S → ℤ`, the matrix `A(S)` over `ℚ`
applied to the cast of `u` is the cast of the integer vector `A(S) u`. -/
private theorem constraintMatrix_map_mulVec_cast {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (u : S → ℤ) :
    ((constraintMatrix S).map (Int.castRingHom ℚ)).mulVec (fun t => (u t : ℚ)) =
      fun r => (((constraintMatrix S).mulVec u r : ℤ) : ℚ) :=
  funext fun r => ((Int.castRingHom ℚ).map_mulVec (constraintMatrix S) u r).symm

private theorem constraintMatrix_rank_ge_nodes {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    (nodes S).card ≤ ((constraintMatrix S).map (Int.castRingHom ℚ)).rank := by
  classical
  obtain ⟨s, hs⟩ := hne
  let z : nodes S := ⟨Fin.init s, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)⟩
  let R := Unit ⊕ {v : nodes S // v ≠ z}
  let row : R → Unit ⊕ nodes S := Sum.map id Subtype.val
  let A := (constraintMatrix S).map (Int.castRingHom ℚ)
  let M : Matrix R S ℚ := A.submatrix row id
  let top : R := Sum.inl ()
  obtain ⟨L, hL, u, hu⟩ := posSolutions_nonempty S ⟨s, hs⟩ hS
  let uq : S → ℚ := fun t => u t
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  have hglobal : M.mulVec uq = (L : ℚ) • Pi.single top 1 := by
    ext r
    change A.mulVec uq (row r) = _
    rw [constraintMatrix_map_mulVec_cast, hu.1]
    cases r with
    | inl r => cases r; simp [rhs, row, top]
    | inr r => simp [rhs, row, top]
  have hsingle : ∀ r : R, ∃ x : S → ℚ, M.mulVec x = Pi.single r 1 := by
    intro r
    cases r with
    | inl r =>
      cases r
      refine ⟨(L : ℚ)⁻¹ • uq, ?_⟩
      rw [Matrix.mulVec_smul, hglobal, smul_smul, inv_mul_cancel₀ hLq, one_smul]
    | inr v =>
      obtain ⟨q, hq, hbal⟩ := pathFlow S (hS z z.2 v.1 v.1.2)
      let qq : S → ℚ := fun t => q t
      let T : ℚ := (∑ t : S, q t : ℤ)
      have hp : M.mulVec qq = T • Pi.single top 1 + Pi.single (Sum.inr v) 1 := by
        ext r
        change A.mulVec qq (row r) = _
        rw [constraintMatrix_map_mulVec_cast]
        cases r with
        | inl r =>
          cases r
          simp [constraintMatrix, Matrix.mulVec, dotProduct, T, row, top]
        | inr w =>
          have hz : (z : Fin k → α) ≠ (w.1 : Fin k → α) :=
            fun h => w.2 (Subtype.ext h.symm)
          have hvw : (v.1 : Fin k → α) = (w.1 : Fin k → α) ↔ v = w := by
            simp only [Subtype.ext_iff]
          change (((incidence S).mulVec q w.1 : ℤ) : ℚ) = _
          rw [hbal]
          simp [Pi.single_apply, top, hz, hvw, eq_comm]
      refine ⟨qq - (T / (L : ℚ)) • uq, ?_⟩
      rw [Matrix.mulVec_sub, hp, Matrix.mulVec_smul, hglobal, smul_smul,
        div_mul_cancel₀ T hLq, add_sub_cancel_left]
  choose g hg using hsingle
  have hsurj : Function.Surjective M.mulVecLin := by
    intro x
    refine ⟨∑ r : R, x r • g r, ?_⟩
    change M.mulVec (∑ r : R, x r • g r) = x
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hg]
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  have hcard : Fintype.card R = (nodes S).card := by
    have hz : 0 < (nodes S).card := Finset.card_pos.mpr ⟨z, z.2⟩
    have hsubcard : Fintype.card {v : nodes S // v ≠ z} = (nodes S).card - 1 := by
      rw [Fintype.card_subtype_compl (fun v : nodes S => v = z)]
      simp
    simp only [R, Fintype.card_sum, Fintype.card_unit, hsubcard]
    omega
  have hrank : M.rank = (nodes S).card := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr hsurj,
      finrank_top, Module.finrank_pi,
      hcard]
  exact hrank.symm.trans_le (Matrix.rank_submatrix_le A row id)

private theorem constraintMatrix_rank_eq_nodes {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    ((constraintMatrix S).map (Int.castRingHom ℚ)).rank = (nodes S).card := by
  let A := (constraintMatrix S).map (Int.castRingHom ℚ)
  have hcol : ∀ s : S, ∑ v : nodes S, A.row (Sum.inr v) s = 0 := by
    intro s
    have key (z : nodes S) :
        (∑ v : nodes S, if (z : Fin k → α) = v then (1 : ℤ) else 0) = 1 := by
      simp only [← Subtype.ext_iff]
      simp
    let p : nodes S := ⟨Fin.init (s : Fin (k + 1) → α),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ s.2)⟩
    let t : nodes S := ⟨Fin.tail (s : Fin (k + 1) → α),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ s.2)⟩
    have hi : ∑ v : nodes S, incidence S v s = 0 := by
      change (∑ v : nodes S, ((if (t : Fin k → α) = v then (1 : ℤ) else 0) -
        (if (p : Fin k → α) = v then 1 else 0))) = 0
      rw [Finset.sum_sub_distrib, key, key, sub_self]
    have hcast := congrArg (Int.castRingHom ℚ) hi
    simpa [A, constraintMatrix, Matrix.row_apply] using hcast
  let c : Unit ⊕ nodes S → ℚ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hsum : ∑ r, c r • A.row r = 0 := by
    ext s
    simpa [c, Fintype.sum_sum_type, Finset.sum_apply] using hcol s
  have hnot : ¬ LinearIndependent ℚ A.row := by
    intro hli
    obtain ⟨s, hs⟩ := hne
    let z : nodes S := ⟨Fin.init s,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)⟩
    have hc := Fintype.linearIndependent_iff.mp hli c hsum (Sum.inr z)
    norm_num [c] at hc
  have hneq : A.rank ≠ Fintype.card (Unit ⊕ nodes S) := by
    intro h
    apply hnot
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Unit ⊕ nodes S) = Module.finrank ℚ (Submodule.span ℚ (Set.range A.row))
    rw [← Matrix.rank_eq_finrank_span_row, h]
  have hbound := Matrix.rank_le_card_height A
  have hcard : Fintype.card (Unit ⊕ nodes S) = (nodes S).card + 1 := by
    simp [Nat.add_comm]
  have hlow := constraintMatrix_rank_ge_nodes S hne hS
  change (nodes S).card ≤ A.rank at hlow
  change A.rank = (nodes S).card
  omega

private theorem integerKernelBasis {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    ∃ v : Fin (S.card - (nodes S).card) → S → ℤ,
      LinearIndependent ℚ (fun i s => (v i s : ℚ)) ∧
      ∀ i, (constraintMatrix S).mulVec (v i) = 0 := by
  classical
  let A := (constraintMatrix S).map (Int.castRingHom ℚ)
  have hdim : Module.finrank ℚ A.mulVecLin.ker = S.card - (nodes S).card := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    have hr : Module.finrank ℚ A.mulVecLin.range = (nodes S).card :=
      (Matrix.finrank_range_mulVecLin A).trans (constraintMatrix_rank_eq_nodes S hne hS)
    rw [hr, Module.finrank_pi, Fintype.card_coe] at h
    omega
  let b := (Module.finBasis ℚ A.mulVecLin.ker).reindex (finCongr hdim)
  have hli : LinearIndependent ℚ (fun i => (b i).1) :=
    b.linearIndependent.map_injOn (Submodule.subtype _) Subtype.val_injective.injOn
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun p : Fin (S.card - (nodes S).card) × S => (b p.1).1 p.2)
  choose v hv using ht
  let w : Fin (S.card - (nodes S).card) → S → ℤ := fun i s => v (i, s)
  have ht0 : (t : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp t.2
  have htq : ((t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ht0
  have hw : ∀ i, (fun s => (w i s : ℚ)) = ((t : ℤ) : ℚ) • (b i).1 := by
    intro i
    funext s
    exact hv (i, s)
  refine ⟨w, ?_, ?_⟩
  · have h := hli.units_smul (fun _ => Units.mk0 ((t : ℤ) : ℚ) htq)
    convert h using 1
    funext i s
    exact hv (i, s)
  · intro i
    have hzero : A.mulVec (fun s => (w i s : ℚ)) = 0 := by
      rw [hw, Matrix.mulVec_smul]
      have hb : A.mulVec (b i).1 = 0 := (b i).2
      rw [hb, smul_zero]
    rw [constraintMatrix_map_mulVec_cast] at hzero
    ext s
    simpa using congrFun hzero s

private theorem determiningCoordinates {ι ρ : Type*} [Fintype ι]
    (A : Matrix ρ ι ℚ) :
    ∃ J : Finset ι, J.card = Fintype.card ι - A.rank ∧
      ∀ x y : ι → ℚ, A.mulVec x = A.mulVec y →
        (∀ j ∈ J, x j = y j) → x = y := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ A.col
  let : Fintype κ := Fintype.ofInjective a ha
  let B : Finset ι := Finset.univ.image a
  have hcard : B.card = A.rank := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    rw [← Matrix.finrank_span_range_col, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  refine ⟨Bᶜ, by rw [Finset.card_compl, hcard], ?_⟩
  intro x y hxy hJ
  have hzero : ∑ i : ι, (x i - y i) • A.col i = 0 := by
    have hv : A.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    ext r
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using congrFun hv r
  have hsel : ∑ j : κ, (x (a j) - y (a j)) • A.col (a j) = 0 := by
    rw [← hzero]
    apply Fintype.sum_of_injective a ha
    · intro i hi
      have hiB : i ∉ B := by simpa [B] using hi
      simp [hJ i (Finset.mem_compl.mpr hiB)]
    · intro i
      rfl
  have hc : ∀ j : κ, x (a j) = y (a j) := by
    have hc := Fintype.linearIndependent_iff.mp hli _ hsel
    intro j
    exact sub_eq_zero.mp (hc j)
  funext i
  by_cases hi : i ∈ B
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hc j
  · exact hJ i (Finset.mem_compl.mpr hi)
private theorem nonnegSolutions_ncard_le_of_coordinates {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (J : Finset S) (N : ℕ)
    (hinj : Set.InjOn (fun u : S → ℤ => fun t : J => u t) (nonnegSolutions S N)) :
    (nonnegSolutions S N).ncard ≤ (N + 1) ^ J.card := by
  let f : (S → ℤ) → (J → ℤ) := fun u t => u t
  let box : Finset (J → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 (N : ℤ)
  have hf : ∀ u ∈ nonnegSolutions S N, f u ∈ (box : Set (J → ℤ)) := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun t =>
      Finset.mem_Icc.mpr ⟨hu.2 t, nonnegSolutions_coord_le S N hu t⟩
  have hcard : box.card = (N + 1) ^ J.card := by
    change (Fintype.piFinset fun _ : J => Finset.Icc 0 (N : ℤ)).card = _
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, sub_zero, Finset.prod_const]
    congr 1
    rw [Finset.card_univ, Fintype.card_coe]
  have hle := Set.ncard_le_ncard_of_injOn f hf hinj box.finite_toSet
  simpa only [Set.ncard_coe_finset, hcard] using hle
private theorem nonnegSolutions_isBigO_of_coordinates {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (J : Finset S) (d : ℕ) (hJ : J.card ≤ d)
    (hinj : ∀ N, Set.InjOn (fun u : S → ℤ => fun t : J => u t) (nonnegSolutions S N)) :
    Asymptotics.IsBigO Filter.atTop
      (fun n => ((nonnegSolutions S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ d) := by
  apply Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ J.card)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_natCast, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  calc
    ((nonnegSolutions S (n - k)).ncard : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) ^ J.card := by
      exact_mod_cast nonnegSolutions_ncard_le_of_coordinates S J (n - k) (hinj _)
    _ ≤ (2 * (n : ℝ)) ^ J.card := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast (by omega : n - k + 1 ≤ 2 * n)
    _ = (2 : ℝ) ^ J.card * (n : ℝ) ^ J.card := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ J.card * (n : ℝ) ^ d := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
      exact pow_le_pow_right₀ (by exact_mod_cast hn) hJ
private theorem nonnegSolutions_isBigO {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    Asymptotics.IsBigO Filter.atTop
      (fun n => ((nonnegSolutions S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
  let A := (constraintMatrix S).map (Int.castRingHom ℚ)
  obtain ⟨J, hcard, hJ⟩ := determiningCoordinates A
  have hinj : ∀ N, Set.InjOn (fun u : S → ℤ => fun t : J => u t)
      (nonnegSolutions S N) := by
    intro N u hu v hv huv
    have hA : A.mulVec (fun t => (u t : ℚ)) = A.mulVec (fun t => (v t : ℚ)) := by
      rw [constraintMatrix_map_mulVec_cast, constraintMatrix_map_mulVec_cast, hu.1, hv.1]
    have heq := hJ (fun t => (u t : ℚ)) (fun t => (v t : ℚ)) hA
      (fun j hj => congrArg ((↑) : ℤ → ℚ) (congrFun huv ⟨j, hj⟩))
    funext j
    have hj : (u j : ℚ) = (v j : ℚ) := congrFun heq j
    exact_mod_cast hj
  apply nonnegSolutions_isBigO_of_coordinates S J _ _ hinj
  rw [hcard, Fintype.card_coe]
  exact Nat.sub_le_sub_left (constraintMatrix_rank_ge_nodes S hne hS) _

private theorem posSolutions_lower_counts {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    ∃ L : ℕ, 0 < L ∧ ∀ M : ℕ, 0 < M →
      (M + 1) ^ (S.card - (nodes S).card) ≤ (posSolutions S (L * M)).ncard := by
  obtain ⟨L, hL, u, hu⟩ := posSolutions_nonempty S hne hS
  obtain ⟨v, hli, hv⟩ := integerKernelBasis S hne hS
  let d := S.card - (nodes S).card
  let C : ℕ := 1 + ∑ i : Fin d, ∑ s : S, (v i s).natAbs
  have hC : 0 < C := by simp [C]
  refine ⟨C * L, Nat.mul_pos hC hL, ?_⟩
  intro M hM
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.Icc 0 M
  let f : (Fin d → ℕ) → (S → ℤ) := fun a =>
    ((C * M : ℕ) : ℤ) • u + ∑ i : Fin d, (a i : ℤ) • v i
  have hf : ∀ a ∈ (box : Set (Fin d → ℕ)), f a ∈ posSolutions S (C * L * M) := by
    intro a ha
    have haM : ∀ i, a i ≤ M := fun i =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha i)).2
    refine ⟨?_, ?_⟩
    · change (constraintMatrix S).mulVec
        (((C * M : ℕ) : ℤ) • u + ∑ i : Fin d, (a i : ℤ) • v i) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hv, smul_zero, Finset.sum_const_zero, add_zero,
        hu.1, smul_smul]
      congr 1
      push_cast
      ring
    · intro s
      have hsumabs : ∑ i : Fin d, (v i s).natAbs ≤ C - 1 := by
        change (∑ i : Fin d, (v i s).natAbs) ≤
          (1 + ∑ i : Fin d, ∑ t : S, (v i t).natAbs) - 1
        rw [Nat.add_sub_cancel_left]
        exact Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun t _ => Nat.zero_le (v i t).natAbs) (Finset.mem_univ s)
      have hterm : ∀ i : Fin d,
          -(M : ℤ) * (v i s).natAbs ≤ (a i : ℤ) * v i s := by
        intro i
        have hai : (a i : ℤ) ≤ M := by exact_mod_cast haM i
        have hlo : -((v i s).natAbs : ℤ) ≤ v i s := by
          simpa using neg_abs_le (v i s)
        have h1 := mul_nonneg (Nat.cast_nonneg (a i))
          (by omega : 0 ≤ v i s + (v i s).natAbs)
        have h2 := mul_nonneg (by omega : 0 ≤ (M : ℤ) - a i)
          (Nat.cast_nonneg (v i s).natAbs : (0 : ℤ) ≤ (v i s).natAbs)
        nlinarith
      have hsum : -(M : ℤ) * ∑ i : Fin d, ((v i s).natAbs : ℤ) ≤
          ∑ i : Fin d, (a i : ℤ) * v i s := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hterm i
      have hsumabs' : (∑ i : Fin d, ((v i s).natAbs : ℤ)) ≤ (C : ℤ) - 1 := by
        have hc : C - 1 + 1 = C := by omega
        have hh : (∑ i : Fin d, ((v i s).natAbs : ℤ)) ≤ ((C - 1 : ℕ) : ℤ) := by
          exact_mod_cast hsumabs
        have hcc : ((C - 1 : ℕ) : ℤ) + 1 = C := by exact_mod_cast hc
        omega
      have hus : (1 : ℤ) ≤ u s := by have hs := hu.2 s; omega
      have hm : (0 : ℤ) < M := by exact_mod_cast hM
      have h1 := mul_nonneg (Nat.cast_nonneg (C * M) : (0 : ℤ) ≤ ((C * M : ℕ) : ℤ))
        (sub_nonneg.mpr hus)
      have h2 := mul_nonneg (Nat.cast_nonneg M : (0 : ℤ) ≤ M)
        (sub_nonneg.mpr hsumabs')
      change 0 < ((C * M : ℕ) : ℤ) * u s + (∑ i : Fin d, (a i : ℤ) • v i) s
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast at h1 ⊢
      nlinarith
  have hinj : Function.Injective f := by
    intro a b hab
    have hsum : (∑ i : Fin d, (a i : ℤ) • v i) = ∑ i : Fin d, (b i : ℤ) • v i :=
      add_left_cancel hab
    have hsumq : (∑ i : Fin d, (a i : ℚ) • (fun s => (v i s : ℚ))) =
        ∑ i : Fin d, (b i : ℚ) • (fun s => (v i s : ℚ)) := by
      ext s
      have hh := congrFun hsum s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
      exact_mod_cast hh
    have heq : (fun i : Fin d => (a i : ℚ)) = fun i : Fin d => (b i : ℚ) :=
      hli.fintypeLinearCombination_injective hsumq
    funext i
    exact_mod_cast congrFun heq i
  have hfinite : (posSolutions S (C * L * M)).Finite :=
    (nonnegSolutions_finite S _).subset (fun w hw => ⟨hw.1, fun s => (hw.2 s).le⟩)
  have hle := Set.ncard_le_ncard_of_injOn f hf hinj.injOn hfinite
  have hcard : box.card = (M + 1) ^ d := by
    rw [Fintype.card_piFinset]
    simp
  simpa only [Set.ncard_coe_finset, hcard] using hle

private theorem posSolutions_lower_bound {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    ∃ L : ℕ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      L ∣ n - (k + 1) + 1 →
        c * (n : ℝ) ^ (S.card - (nodes S).card) ≤ (posSolutions S (n - k)).ncard := by
  obtain ⟨L, hL, hcount⟩ := posSolutions_lower_counts S hne hS
  let d := S.card - (nodes S).card
  have hden : (0 : ℝ) < 2 * (L : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hL)
  refine ⟨L, hL, (1 / (2 * (L : ℝ))) ^ d, pow_pos (one_div_pos.mpr hden) _, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max (k + 1) (2 * k))] with n hn
  intro hdiv
  have hnk : k + 1 ≤ n := (le_max_left _ _).trans hn
  have hnk2 : 2 * k ≤ n := (le_max_right _ _).trans hn
  have hsub : n - (k + 1) + 1 = n - k := by omega
  rw [hsub] at hdiv
  obtain ⟨M, hM⟩ := hdiv
  have hm : 0 < M := by
    by_contra hm
    have hM0 : M = 0 := by omega
    simp [hM0] at hM
    omega
  have hratio : (n : ℝ) / (2 * (L : ℝ)) ≤ M := by
    apply (div_le_iff₀ hden).mpr
    have hle : n ≤ 2 * (L * M) := by omega
    have hh : (n : ℝ) ≤ 2 * ((L : ℝ) * M) := by exact_mod_cast hle
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh
  have hbase : 1 / (2 * (L : ℝ)) * (n : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
    have hh := hratio.trans (Nat.cast_le.mpr (Nat.le_succ M) :
      (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ))
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
  have hcounts : (((M + 1 : ℕ) : ℝ) ^ d) ≤ (posSolutions S (n - k)).ncard := by
    have hh := hcount M hm
    rw [← hM] at hh
    exact_mod_cast hh
  calc
    (1 / (2 * (L : ℝ))) ^ d * (n : ℝ) ^ d =
        (1 / (2 * (L : ℝ)) * (n : ℝ)) ^ d := (mul_pow _ _ _).symm
    _ ≤ (((M + 1 : ℕ) : ℝ) ^ d) :=
      pow_le_pow_left₀ (mul_nonneg (one_div_nonneg.mpr hden.le) (Nat.cast_nonneg _)) hbase d
    _ ≤ (posSolutions S (n - k)).ncard := hcounts

private theorem closedProfiles_isThetaPrime_of_counts {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hS : IsStronglyConnected S)
    (hupper : Asymptotics.IsBigO Filter.atTop
      (fun n => ((nonnegSolutions S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)))
    (hlower : ∃ L : ℕ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      L ∣ n - (k + 1) + 1 →
        c * (n : ℝ) ^ (S.card - (nodes S).card) ≤ (posSolutions S (n - k)).ncard) :
    IsThetaPrime (k + 1) (fun n => ((closedProfiles S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card)) := by
  have hupper' : Asymptotics.IsBigO Filter.atTop
      (fun n => ((closedProfiles S (n - k)).ncard : ℝ))
      (fun n => ((nonnegSolutions S (n - k)).ncard : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro n
    simpa only [Real.norm_natCast] using
      (Nat.cast_le.mpr (Set.ncard_le_ncard (closedProfiles_subset_nonnegSolutions S (n - k))
        (nonnegSolutions_finite S (n - k))) :
          ((closedProfiles S (n - k)).ncard : ℝ) ≤ (nonnegSolutions S (n - k)).ncard)
  refine ⟨hupper'.trans hupper, ?_⟩
  obtain ⟨L, hL, c, hc, hlower⟩ := hlower
  refine ⟨L, hL, c, hc, ?_⟩
  filter_upwards [hlower, Filter.eventually_ge_atTop (k + 1)] with n hn hnk
  intro hdiv
  exact (hn hdiv).trans (Nat.cast_le.mpr
    (closedProfiles_ncard_sandwich S hS (by omega : 0 < n - k)).1)

/-- **Order of growth for closed words** (Kiah, Puleo and Milenkovic, Theorem 3.3). Let `S` be
a nonempty set of `(k + 1)`-grams over an alphabet `α` with decidable equality, and suppose that
the restricted de Bruijn graph `D(S)` is strongly connected. Then the number `|p𝓠̄(n;S)|` of
restricted profiles of closed words of length `n` whose `ℓ`-grams lie in `S`, `ℓ = k + 1`, is
`Θ'(n ^ (|S| - |V(S)|))`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3. -/
public theorem card_closedProfiles_isThetaPrime {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin (k + 1) → α)) (hne : S.Nonempty) (hS : IsStronglyConnected S) :
    IsThetaPrime (k + 1) (fun n => ((closedProfiles S (n - k)).ncard : ℝ))
      (fun n => (n : ℝ) ^ (S.card - (nodes S).card))
    := by
  apply closedProfiles_isThetaPrime_of_counts S hS
  · exact nonnegSolutions_isBigO S hne hS
  · exact posSolutions_lower_bound S hne hS

end Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime
