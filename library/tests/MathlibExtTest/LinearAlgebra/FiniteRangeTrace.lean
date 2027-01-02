/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteRangeTrace
import Mathlib.Tactic

/-!
# The trace of an endomorphism with finite-dimensional range: the shifts

On the space of sequences with values in a field, the left shift `L` and the right shift `R` satisfy
`L ∘ R = 1`, and `1 - R ∘ L` is the projection onto the sequences supported at `0`. The trace of the
commutator of the shifts is therefore `1`, and so is the image in the field of the index of `L`.
Without finite-dimensional ranges the trace is zero by convention, and it is not additive.
-/

noncomputable section

open LinearMap Module

namespace MathlibExtTest.LinearAlgebra.FiniteRangeTrace

variable (k : Type*) [Field k]

/-- The left shift. -/
private def left : (ℕ → k) →ₗ[k] ℕ → k := LinearMap.funLeft k k Nat.succ

/-- The right shift. -/
private def right : (ℕ → k) →ₗ[k] ℕ → k where
  toFun f n := n.casesOn 0 f
  map_add' f g := by ext n; cases n <;> simp
  map_smul' c f := by ext n; cases n <;> simp

private theorem left_comp_right : left k ∘ₗ right k = .id := rfl

/-- The projection onto the sequences supported at `0`. -/
private def proj₀ : (ℕ → k) →ₗ[k] ℕ → k := single k (fun _ ↦ k) 0 ∘ₗ proj 0

private theorem right_comp_left : right k ∘ₗ left k - .id = -proj₀ k := by
  ext f n
  cases n <;> simp [left, right, proj₀, LinearMap.funLeft_apply]

private theorem hasFiniteRange_proj₀ : (proj₀ k).HasFiniteRange :=
  (HasFiniteRange.of_finite_dom (f := single k (fun _ : ℕ ↦ k) 0)).comp_right _

private theorem finiteRangeTrace_proj₀ : (proj₀ k).finiteRangeTrace = 1 := by
  rw [proj₀, finiteRangeTrace_comp_comm HasFiniteRange.of_isNoetherian_rng, proj_comp_single_same,
    finiteRangeTrace_eq_trace, trace_id, finrank_self, Nat.cast_one]

/-- The trace of the projection is the dimension of its range. -/
private theorem finiteRangeTrace_proj₀_eq_finrank :
    (proj₀ k).finiteRangeTrace = (finrank k (range (proj₀ k)) : k) :=
  have : FiniteDimensional k (range (proj₀ k)) := Module.Finite.of_fg (hasFiniteRange_proj₀ k)
  finiteRangeTrace_of_isProj ⟨mem_range_self _, by
    rintro _ ⟨f, rfl⟩
    simp [proj₀]⟩

private theorem finiteRangeTrace_proj₀_sub_smul (c : k) :
    (proj₀ k - c • proj₀ k).finiteRangeTrace = 1 - c := by
  have h := hasFiniteRange_proj₀ k
  rw [finiteRangeTrace_sub h (h.smul c), finiteRangeTrace_smul c h, finiteRangeTrace_proj₀,
    mul_one]

/-- The trace of the restriction to a finite-dimensional subspace that contains the range does not
depend on the subspace. -/
private theorem trace_restrict_eq {V : Type*} [AddCommGroup V] [Module k V] {f : V →ₗ[k] V}
    {U U' : Submodule k V} [FiniteDimensional k U] [FiniteDimensional k U'] (h : range f ≤ U)
    (h' : range f ≤ U') : trace k U (f.restrict fun x _ ↦ h (mem_range_self f x)) =
      trace k U' (f.restrict fun x _ ↦ h' (mem_range_self f x)) :=
  (finiteRangeTrace_eq_of_range_le h).symm.trans (finiteRangeTrace_eq_of_range_le h')

/-- The trace of the commutator of the shifts is `1`, unlike that of a commutator of endomorphisms
of a finite-dimensional space, which is `0`. -/
private theorem finiteRangeTrace_commutator_shifts :
    (left k ∘ₗ right k - right k ∘ₗ left k).finiteRangeTrace = 1 := by
  rw [left_comp_right, ← neg_sub, right_comp_left, neg_neg, finiteRangeTrace_proj₀]

private theorem hasFiniteRange_right_comp_left : (right k ∘ₗ left k - .id).HasFiniteRange := by
  rw [right_comp_left]; exact (hasFiniteRange_proj₀ k).neg

private theorem hasFiniteRange_left_comp_right : (left k ∘ₗ right k - .id).HasFiniteRange := by
  rw [left_comp_right, sub_self]; exact HasFiniteRange.zero

/-- The left shift has finite-dimensional kernel and cokernel, since the right shift is an inverse
of it up to maps of finite-dimensional range. -/
private theorem finiteDimensional_ker_coker_left :
    FiniteDimensional k (ker (left k)) ∧ FiniteDimensional k ((ℕ → k) ⧸ range (left k)) :=
  finiteDimensional_ker_coker_of_quasiInverse (hasFiniteRange_right_comp_left k)
    (hasFiniteRange_left_comp_right k)

/-- The formula for the index by traces gives `1` for the image in the field of the index of the
left shift. -/
private theorem intCast_index_left : ((left k).index : k) = 1 := by
  rw [index_eq_finiteRangeTrace_sub (hasFiniteRange_right_comp_left k)
    (hasFiniteRange_left_comp_right k), left_comp_right, sub_self, right_comp_left,
    finiteRangeTrace_neg (hasFiniteRange_proj₀ k), finiteRangeTrace_proj₀, finiteRangeTrace_zero,
    zero_sub, neg_neg]

/-- In characteristic zero the formula determines the index itself. -/
private theorem index_left [CharZero k] : (left k).index = 1 := by
  exact_mod_cast intCast_index_left k

/-- An endomorphism with infinite-dimensional range has trace zero, by convention. -/
private theorem finiteRangeTrace_of_not_hasFiniteRange {V : Type*} [AddCommGroup V] [Module k V]
    {f : V →ₗ[k] V} (h : ¬ f.HasFiniteRange) : f.finiteRangeTrace = 0 := by
  rw [finiteRangeTrace, trace, dite_eq_right, LinearMap.zero_apply]
  rintro ⟨s, ⟨b⟩⟩
  have : Module.Finite k (range f) := .of_basis b
  exact h (Module.Finite.iff_fg.mp this)

private theorem not_hasFiniteRange_id : ¬ (.id : (ℕ → k) →ₗ[k] ℕ → k).HasFiniteRange := by
  intro h
  have h1 : Module.Finite k (ℕ → k) := by
    rw [Module.finite_def, ← range_id (R := k) (M := ℕ → k)]; exact h
  exact not_finite_iff_infinite.mpr inferInstance (Pi.linearIndependent_single_one ℕ k).finite

/-- The trace is not additive on endomorphisms with infinite-dimensional range: the identity is the
sum of the projections `1 - P` and `P`, whose traces are `0` and `1`, and has trace `0`. -/
private theorem finiteRangeTrace_add_ne :
    ((.id - proj₀ k) + proj₀ k).finiteRangeTrace ≠
      (.id - proj₀ k).finiteRangeTrace + (proj₀ k).finiteRangeTrace := by
  have h : ¬ (.id - proj₀ k : (ℕ → k) →ₗ[k] ℕ → k).HasFiniteRange := fun h ↦
    not_hasFiniteRange_id k (by simpa using h.add (hasFiniteRange_proj₀ k))
  rw [sub_add_cancel, finiteRangeTrace_of_not_hasFiniteRange k (not_hasFiniteRange_id k),
    finiteRangeTrace_of_not_hasFiniteRange k h, finiteRangeTrace_proj₀, zero_add]
  exact zero_ne_one

end MathlibExtTest.LinearAlgebra.FiniteRangeTrace
