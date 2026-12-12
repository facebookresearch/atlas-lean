/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Control.PermutationSymmetry
import Mathlib.RepresentationTheory.Maschke

/-!
# Two-node permutation symmetry tests

`DomainsTest.Biology.PermutationSymmetry.swap` and
`DomainsTest.Biology.PermutationSymmetry.dynamics` specify a two-node swap.
`DomainsTest.Biology.PermutationSymmetry.input` has equal, nonzero gains, and
`DomainsTest.Biology.PermutationSymmetry.output` adds the two coordinates.
`DomainsTest.Biology.PermutationSymmetry.antisymmetric` specifies a hidden, unreachable state.

## Main results

* `DomainsTest.Biology.PermutationSymmetry.swap_ne_one`
* `DomainsTest.Biology.PermutationSymmetry.input_nonzero`
* `DomainsTest.Biology.PermutationSymmetry.output_nonzero`
* `DomainsTest.Biology.PermutationSymmetry.input_fixed`
* `DomainsTest.Biology.PermutationSymmetry.output_fixed`
* `DomainsTest.Biology.PermutationSymmetry.swap_obstructions`
* `DomainsTest.Biology.PermutationSymmetry.antisymmetric_hidden_and_unreachable`
* `DomainsTest.Biology.PermutationSymmetry.group_commutes`
* `DomainsTest.Biology.PermutationSymmetry.adapted_coordinates_and_missing_blocks`
* `DomainsTest.Biology.PermutationSymmetry.permutation_two_cases`
* `DomainsTest.Biology.PermutationSymmetry.negativeRepresentation`
* `DomainsTest.Biology.PermutationSymmetry.swap_negative_iff`
* `DomainsTest.Biology.PermutationSymmetry.negative_isotypic_exists`
* `DomainsTest.Biology.PermutationSymmetry.concrete_missing_block`

The tests exercise both individual obstructions, cross-block coordinates of the isotypic
basis, zero reachable coordinates for zero input rows, and zero output derivatives for zero
output columns.
`DomainsTest.Biology.PermutationSymmetry.concrete_missing_block` constructs a nonzero isotypic
block with both zero input rows and zero output columns and applies both block obstructions.

## References

A. J. Whalen, S. N. Brennan, T. D. Sauer and S. J. Schiff, "Observability and
controllability of nonlinear networks: the role of symmetry", Physical Review X 5 (2015),
011005, Sections II and V, Equations (19)–(29), https://doi.org/10.1103/PhysRevX.5.011005;
H. Rubin and H. E. Meadows, "Controllability and observability in linear time-variable
networks with arbitrary symmetry groups", Bell System Technical Journal 51 (1972), 507–542.
-/

namespace DomainsTest.Biology.PermutationSymmetry

open WantedExt.Biology.PermutationSymmetryWanted MathlibExt.Analysis.Control

private def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private noncomputable def dynamics :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (nodePermutation 2 swap).toContinuousLinearMap

private noncomputable def input :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 2 => EuclideanSpace.proj (0 : Fin 1))

private noncomputable def output :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 =>
      EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2))

private theorem swap_ne_one : swap ≠ 1 := by
  intro h
  have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simp [swap] at this

private theorem input_nonzero : input ≠ 0 := by
  intro h
  have := congrArg (fun f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    f (EuclideanSpace.single 0 1) 0) h
  simp [input, EuclideanSpace.equiv] at this

private theorem output_nonzero : output ≠ 0 := by
  intro h
  have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) =>
    f (EuclideanSpace.single 0 1) 0) h
  simp [output, EuclideanSpace.equiv] at this

private theorem input_fixed : dynamics.comp input = input := by
  ext u i
  simp [dynamics, nodePermutation, input, EuclideanSpace.equiv, Equiv.piCongrLeft']

private theorem output_fixed : output.comp dynamics = output := by
  ext x i
  fin_cases i
  simp [output, dynamics, nodePermutation, swap, EuclideanSpace.equiv,
    Equiv.piCongrLeft', add_comm]

private theorem swap_obstructions :
    input ≠ 0 ∧ output ≠ 0 ∧
    kalmanSubspace dynamics input ≤ Module.End.eigenspace dynamics.toLinearMap 1 ∧
    Module.End.eigenspace dynamics.toLinearMap 1 ≠ ⊤ ∧
    LinearMap.range (dynamics.toLinearMap - LinearMap.id) ≠ ⊥ ∧
    LinearMap.range (dynamics.toLinearMap - LinearMap.id) ≤
      unobservableSubspace 2 1 dynamics output ∧
    ¬ IsControllableOn dynamics input 1 ∧ ¬ IsObservable 2 1 dynamics output := by
  have h := (permutationSymmetry_obstructs_controllability_and_observability
    2 1 1 dynamics input output 1 zero_lt_one).1 swap swap_ne_one rfl
  obtain ⟨hle, hproper, hcontrol⟩ := h.1 input_fixed
  obtain ⟨hrange, hunobs, hobs⟩ := h.2 output_fixed
  exact ⟨input_nonzero, output_nonzero, hle, hproper, hrange, hunobs, hcontrol, hobs⟩

private noncomputable def antisymmetric : EuclideanSpace ℝ (Fin 2) :=
  dynamics (EuclideanSpace.single 0 1) - EuclideanSpace.single 0 1

private theorem antisymmetric_hidden_and_unreachable :
    antisymmetric ≠ 0 ∧ antisymmetric ∈ unobservableSubspace 2 1 dynamics output ∧
      antisymmetric ∉ kalmanSubspace dynamics input := by
  have h := (permutationSymmetry_obstructs_controllability_and_observability
    2 1 1 dynamics input output 1 zero_lt_one).1 swap swap_ne_one rfl
  have hhidden : antisymmetric ∈ unobservableSubspace 2 1 dynamics output :=
    (h.2 output_fixed).2.1 ⟨EuclideanSpace.single 0 1, rfl⟩
  refine ⟨?_, hhidden, ?_⟩
  · intro hz
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hz
    norm_num [antisymmetric, dynamics, nodePermutation, swap] at hcoord
  · intro hreach
    have hfix := (h.1 input_fixed).1 hreach
    rw [Module.End.mem_eigenspace_iff, one_smul] at hfix
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hfix
    norm_num [antisymmetric, dynamics, nodePermutation, swap] at hcoord

private theorem permutation_two_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = swap := by
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  generalize h0 : σ 0 = a at hne
  generalize h1 : σ 1 = b at hne
  fin_cases a <;> fin_cases b
  · simp at hne
  · left
    apply Equiv.ext
    intro i
    fin_cases i <;> simp_all
  · right
    apply Equiv.ext
    intro i
    fin_cases i <;> simp_all [swap]
  · simp at hne

private theorem group_commutes (g : (⊤ : Subgroup (Equiv.Perm (Fin 2)))) :
    (nodePermutation 2 g.val).toContinuousLinearMap * dynamics =
      dynamics * (nodePermutation 2 g.val).toContinuousLinearMap := by
  have hg := permutation_two_cases g.val
  rcases hg with hg | hg
  · rw [hg]
    have hid : (nodePermutation 2 (1 : Equiv.Perm (Fin 2))).toContinuousLinearMap = 1 := by
      ext x i
      rfl
    rw [hid, one_mul, mul_one]
  · rw [hg]
    rfl

private noncomputable def negativeRepresentation :
    Subrepresentation (nodeRepresentation 2 (⊤ : Subgroup (Equiv.Perm (Fin 2)))) where
  toSubmodule := LinearMap.ker output.toLinearMap
  apply_mem_toSubmodule g x hx := by
    change output x = 0 at hx
    change output ((nodeRepresentation 2 (⊤ : Subgroup (Equiv.Perm (Fin 2)))) g x) = 0
    rcases permutation_two_cases g.val with hg | hg
    · have hρ : nodeRepresentation 2 (⊤ : Subgroup (Equiv.Perm (Fin 2))) g = 1 := by
        change (nodePermutation 2 g.val).toLinearMap = 1
        rw [hg]
        ext y i
        rfl
      simpa only [hρ, one_apply_eq_self] using hx
    · have hρ : nodeRepresentation 2 (⊤ : Subgroup (Equiv.Perm (Fin 2))) g =
          dynamics.toLinearMap := by
            change (nodePermutation 2 g.val).toLinearMap = dynamics.toLinearMap
            rw [hg]
            rfl
      change output ((nodeRepresentation 2 (⊤ : Subgroup (Equiv.Perm (Fin 2)))) g x) = 0
      rw [hρ]
      exact (congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) =>
        f x) output_fixed).trans hx

private theorem swap_negative_iff (x : EuclideanSpace ℝ (Fin 2)) :
    dynamics x = -x ↔ output x = 0 := by
  constructor
  · intro hx
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) hx
    simp [dynamics, nodePermutation, swap] at h0
    ext i
    fin_cases i
    simp [output, EuclideanSpace.equiv, h0]
  · intro hx
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) hx
    simp [output, EuclideanSpace.equiv] at h0
    ext i
    fin_cases i <;> simp [dynamics, nodePermutation, swap] <;> linarith

private theorem negative_isotypic_exists :
    ∃ V ∈ isotypicSpaces 2 (⊤ : Subgroup (Equiv.Perm (Fin 2))),
      V ≠ ⊥ ∧ V ≤ LinearMap.ker output.toLinearMap := by
  classical
  let G := (⊤ : Subgroup (Equiv.Perm (Fin 2)))
  let ρ := nodeRepresentation 2 G
  let R := MonoidAlgebra ℝ G
  let : NeZero (Nat.card G : ℝ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let N := negativeRepresentation.asSubmodule
  have hN : N ≠ ⊥ := by
    intro h
    have hm : antisymmetric ∈ negativeRepresentation.toSubmodule := by
      change output antisymmetric = 0
      ext i
      simp [antisymmetric, dynamics, nodePermutation, swap, output, EuclideanSpace.equiv]
    have hreal : negativeRepresentation.toSubmodule = ⊥ :=
      congrArg (fun S : Submodule R ρ.asModule => (Subrepresentation.ofSubmodule' S).toSubmodule) h
    rw [hreal] at hm
    exact antisymmetric_hidden_and_unreachable.1 ((Submodule.mem_bot ℝ).mp hm)
  obtain ⟨S, hSN, hS⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le N).resolve_left hN
  let : IsSimpleModule R S := hS
  let U := isotypicComponent R ρ.asModule S
  have hU : U ≤ N := by
    apply sSup_le
    rintro K ⟨e⟩ x hx
    let g : G := ⟨swap, Subgroup.mem_top _⟩
    have hSnegative (y : S) : (MonoidAlgebra.single g (1 : ℝ)) • y = -y := by
      apply Subtype.ext
      have hy : output y.val = 0 := hSN y.property
      have hyneg := (swap_negative_iff y.val).mpr hy
      change (MonoidAlgebra.single g (1 : ℝ)) • y.val = -y.val
      rw [Representation.single_smul, one_smul]
      change dynamics y.val = -y.val
      exact hyneg
    have hxnegative : (MonoidAlgebra.single g (1 : ℝ)) • (⟨x, hx⟩ : K) = -(⟨x, hx⟩ : K) := by
      apply e.injective
      simp only [map_smul, map_neg]
      exact hSnegative _
    have hxreal : dynamics x = -x := by
      have h : (MonoidAlgebra.single g (1 : ℝ)) • x = -x :=
        congrArg (fun y : K => y.val) hxnegative
      rw [Representation.single_smul, one_smul] at h
      change dynamics x = -x at h
      exact h
    exact (swap_negative_iff x).mp hxreal
  refine ⟨(Subrepresentation.ofSubmodule' U).toSubmodule, ⟨U, ⟨S, hS, rfl⟩, rfl⟩, ?_, hU⟩
  intro hz
  have hzero : U = ⊥ :=
    Submodule.restrictScalars_injective ℝ R ρ.asModule hz
  exact (bot_lt_isotypicComponent S).ne' hzero

private theorem concrete_missing_block :
    ∃ (r : ℕ) (W : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (α : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (block : Fin 2 → Fin r) (j : Fin r),
      W j ≠ ⊥ ∧
      (∀ i, block i = j → ∀ u, inner ℝ (α i) (input u) = 0) ∧
      (∀ i, block i = j → output (α i) = 0) ∧
      kalmanSubspace dynamics input ≤ (W j)ᗮ ∧
      W j ≤ unobservableSubspace 2 1 dynamics output ∧
      ¬ IsControllableOn dynamics input 1 ∧ ¬ IsObservable 2 1 dynamics output := by
  obtain ⟨r, W, α, block, hrange, _, _, _, _, hspan, _, hblocks⟩ :=
    (permutationSymmetry_obstructs_controllability_and_observability
      2 1 1 dynamics input output 1 zero_lt_one).2 ⊤ group_commutes
  obtain ⟨V, hV, hne, hker⟩ := negative_isotypic_exists
  rw [← hrange] at hV
  obtain ⟨j, rfl⟩ := hV
  have hα (i : Fin 2) (hi : block i = j) : α i ∈ W j := by
    rw [hspan]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hcols : ∀ i, block i = j → output (α i) = 0 :=
    fun i hi => hker (hα i hi)
  have hrows : ∀ i, block i = j → ∀ u, inner ℝ (α i) (input u) = 0 := by
    intro i hi u
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (hcols i hi)
    simp [output, EuclideanSpace.equiv] at h0
    simp [PiLp.inner_apply, input, EuclideanSpace.equiv, Fin.sum_univ_two]
    rw [← mul_add, h0, mul_zero]
  exact ⟨r, W, α, block, j, hne, hrows, hcols,
    ((hblocks j).1 hrows).1, ((hblocks j).2 hcols).1,
    ((hblocks j).1 hrows).2, ((hblocks j).2 hcols).2⟩

private theorem adapted_coordinates_and_missing_blocks :
    ∃ (r : ℕ) (W : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (α : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (block : Fin 2 → Fin r),
      Set.range W = isotypicSpaces 2 ⊤ ∧ (∀ j, W j ≠ ⊥) ∧
      (∀ i j, block i ≠ block j → α.repr (dynamics (α j)) i = 0) ∧
      (∀ j,
        ((∀ i, block i = j → ∀ u, inner ℝ (α i) (input u) = 0) →
          ∀ i, block i = j → ∀ x, x ∈ kalmanSubspace dynamics input → α.repr x i = 0) ∧
        ((∀ i, block i = j → output (α i) = 0) →
          ∀ x, x ∈ W j → output x = 0 ∧ output (dynamics x) = 0)) := by
  obtain ⟨r, W, α, block, hrange, _, _, _, hinvar, hspan, hcross, hblocks⟩ :=
    (permutationSymmetry_obstructs_controllability_and_observability
      2 1 1 dynamics input output 1 zero_lt_one).2 ⊤ group_commutes
  refine ⟨r, W, α, block, hrange, fun j => (hinvar j).1, ?_, ?_⟩
  · intro i j hij
    simpa only [OrthonormalBasis.repr_apply_apply] using hcross i j hij
  · intro j
    constructor
    · intro hrows i hi x hx
      have hα : α i ∈ W j := by
        rw [hspan]
        exact Submodule.subset_span ⟨i, hi, rfl⟩
      simpa only [OrthonormalBasis.repr_apply_apply] using ((hblocks j).1 hrows).1 hx (α i) hα
    · intro hcols x hx
      have hhidden := ((hblocks j).2 hcols).1 hx
      rw [unobservableSubspace] at hhidden
      have hder := (Submodule.mem_iInf _).mp hhidden
      constructor
      · simpa using hder (0 : Fin 2)
      · simpa using hder (1 : Fin 2)

end DomainsTest.Biology.PermutationSymmetry
