/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47.Affine
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# A family of bilinear forms on the regular module

Order the basis to choose one orientation of each off-diagonal pair. Evaluate
the resulting form in each translated frame to obtain equivariance without an
invariant order. For the symmetrized form on a vector and its translate, the
off-diagonal terms cancel, leaving a parity times the observation.
-/

public noncomputable section

namespace GroupLawSeparation

/-- The finitely supported regular module of the projection group over the
two-element field. -/
abbrev V := Q →₀ F

/-- The basis vector with coefficient one at the specified group element. -/
@[expose] def basis (i : Q) : V := Finsupp.single i 1

/-- Linear action by left multiplication on basis indices. -/
def act (q : Q) : V →ₗ[F] V := Finsupp.lmapDomain F F (q * ·)

/-- Left multiplication takes the basis vector at an index to the basis vector
at the product, by `Finsupp.mapDomain_single`. -/
@[simp] theorem act_basis (q i : Q) : act q (basis i) = basis (q * i) := by
  rw [act, basis, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, basis]

/-- The identity acts trivially on every vector by `Finsupp.mapDomain_fun_id`. -/
@[simp] theorem act_one (v : V) : act 1 v = v := by
  simp [act]

/-- By `Finsupp.lmapDomain_comp`, the action of a product is the composition
of the two actions. -/
theorem act_act (q r : Q) (v : V) : act q (act r v) = act (q * r) v := by
  rw [act, act, ← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp, act]
  simp [Function.comp_def, mul_assoc]

/-- Sum the coefficients at all indices with the same triangle symmetry as the
specified group element. -/
def parity (k : Q) : V →ₗ[F] F :=
  Finsupp.linearCombination F fun i : Q => if i.s = k.s then 1 else 0

/-- By `Finsupp.linearCombination_single`, the parity on a basis vector is one
for matching symmetries and zero otherwise. -/
@[simp] theorem parity_basis (k i : Q) :
    parity k (basis i) = if i.s = k.s then 1 else 0 := by
  simp [parity, basis, Finsupp.linearCombination_single]

private abbrev orientation : LinearOrder Q := by
  classical
  exact linearOrderOfSTO WellOrderingRel

private def entry (b : ℕ → F) (i j : Q) : F := by
  let := orientation
  exact if i < j ∧ i.s = 1 ∧ j.s = 1 then observe b (i.a + j.a) else 0

private def form (b : ℕ → F) : V →ₗ[F] V →ₗ[F] F :=
  Finsupp.linearCombination F fun i => Finsupp.linearCombination F (entry b i)

private theorem form_basis (b : ℕ → F) (i j : Q) : form b (basis i) (basis j) = entry b i j := by
  simp [form, basis, Finsupp.linearCombination_single]

private theorem form_symm (b : ℕ → F) (i j : Q) :
    form b (basis i) (basis j) + form b (basis j) (basis i) =
      if i.s = 1 ∧ j.s = 1 then observe b (i.a + j.a) else 0 := by
  let := orientation
  rw [form_basis, form_basis, entry, entry]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt]
  · simp [add_twice]
  · simp [h, h.not_gt, add_comm j.a, and_comm]

/-- Move both indices by the inverse of the given coordinate. For a basis
pair in strictly increasing order after this move, with both resulting
symmetries trivial, use the observation of the sum of the resulting
translation coordinates. Use zero on the other basis pairs and extend
bilinearly. -/
def β (b : ℕ → F) (k : Q) : V →ₗ[F] V →ₗ[F] F :=
  (form b).compl₁₂ (act k⁻¹) (act k⁻¹)

/-- Acting on both vectors moves the coordinate by the inverse action. -/
theorem β_act (b : ℕ → F) (k q : Q) (v w : V) :
    β b k (act q v) (act q w) = β b (q⁻¹ * k) v w := by
  simp only [β, LinearMap.compl₁₂_apply, act_act, mul_inv_rev, inv_inv]

private theorem translated_basis (b : ℕ → F) (k : Q) (a : A) (i j : Q) :
    β b k (basis i) (act (translate a) (basis j)) +
      β b k (act (translate a) (basis j)) (basis i) =
      if i.s = k.s ∧ j.s = k.s then observe b (i.a + (a + j.a)) else 0 := by
  simp only [β, LinearMap.compl₁₂_apply, act_basis, form_symm, Q.mul_s, Q.inv_s,
    translate_s, one_mul, inv_mul_eq_one, observe_left, translate_mul_a, eq_comm (a := k.s)]

/-- The symmetrized form at any coordinate on a vector and its translate
is the parity for that coordinate times the observation of the translation pair. -/
theorem translated_diag (b : ℕ → F) (k : Q) (a : A) (v : V) :
    β b k v (act (translate a) v) + β b k (act (translate a) v) v =
      parity k v * observe b a := by
  apply diag (β b k + (β b k).flip) (act (translate a))
    (fun i => if i.s = k.s then 1 else 0) (observe b a) _ _ v
  · intro i j
    change β b k (basis i) (act (translate a) (basis j)) +
        β b k (act (translate a) (basis j)) (basis i) =
      β b k (basis j) (act (translate a) (basis i)) +
        β b k (act (translate a) (basis i)) (basis j)
    simp only [translated_basis, and_comm, add_comm, add_left_comm]
  · intro i
    change β b k (basis i) (act (translate a) (basis i)) +
      β b k (act (translate a) (basis i)) (basis i) = _
    rw [translated_basis, add_left_comm, add_twice, add_zero]
    split_ifs <;> simp_all

end GroupLawSeparation
