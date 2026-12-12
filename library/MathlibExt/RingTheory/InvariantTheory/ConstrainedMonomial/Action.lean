/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Invariants
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Tactic

/-!
# The action of the product-constrained monomial group
-/

@[expose] public noncomputable section
open MvPolynomial
namespace ConstrainedMonomial
variable {I F : Type*} [Fintype I] [Field F] {d q : ℕ}

private def pull (π : Equiv.Perm I) (a : phases I F d q) : phases I F d q :=
  ⟨fun i => a.val (π.symm i), by
    change (∏ i, a.val (π.symm i)) ^ q = 1
    rw [Equiv.prod_comp π.symm a.val]; exact a.property⟩

@[no_expose] def permute : Equiv.Perm I →* MulAut (phases I F d q) where
  toFun π := {
    toFun := pull π
    invFun := pull π.symm
    left_inv := fun a => Subtype.ext (funext fun i => by simp [pull])
    right_inv := fun a => Subtype.ext (funext fun i => by simp [pull])
    map_mul' := fun _ _ => rfl }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

private lemma sub_mul (g h : phases I F d q ⋊[permute] Equiv.Perm I) :
    substitute (g * h).left (g * h).right = (substitute g.left g.right).comp
      (substitute h.left h.right) := by
  ext1 i; rw [AlgHom.comp_apply, substitute_X, substitute_X, map_mul, substitute_X]
  rw [show substitute g.left g.right (C (h.left.val (h.right i)).val.val) = _ from
    (substitute g.left g.right).commutes _]
  change C ((g.left.val (g.right (h.right i))).val.val *
    (h.left.val (g.right.symm (g.right (h.right i)))).val.val) * X _ = _
  simp [mul_left_comm, mul_assoc]

private lemma sub_one : substitute (1 : phases I F d q) 1 = AlgHom.id F _ := by
  ext1 i; rw [substitute_X]; simp

/-- **The product constraint is stable under permutations of the monomial phases.**
Permutations act on the allowed diagonal phases by relabelling coordinates, since the
product of the entries does not change. Their semidirect product acts on formal polynomials
by algebra automorphisms: it permutes the variable indices and scales the target variable
by the phase at its new index.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.7, printed pp. 325–326, for the constrained
monomial group. The action with this coordinate convention over any field is derived here. -/
@[no_expose] def monomialAction : (phases I F d q ⋊[permute] Equiv.Perm I) →*
    (MvPolynomial I F ≃ₐ[F] MvPolynomial I F) where
  toFun g := AlgEquiv.ofAlgHom (substitute g.left g.right) (substitute g⁻¹.left g⁻¹.right)
    (by rw [← sub_mul, mul_inv_cancel]; exact sub_one)
    (by rw [← sub_mul, inv_mul_cancel]; exact sub_one)
  map_one' := by ext1 p; change substitute (1 : phases I F d q) 1 p = p; rw [sub_one]; rfl
  map_mul' g h := by ext1 p; change substitute (g * h).left (g * h).right p = _; rw [sub_mul]; rfl

lemma monomialAction_apply (g : phases I F d q ⋊[permute] Equiv.Perm I) (p : MvPolynomial I F) :
    monomialAction g p = substitute g.left g.right p := by unfold monomialAction; rfl

lemma monomialAction_X (g : phases I F d q ⋊[permute] Equiv.Perm I) (i : I) :
    monomialAction g (X i) = C (g.left.val (g.right i)).val.val * X (g.right i) := substitute_X ..

lemma fixed_eq : fixed I F d q = FixedPoints.subalgebra F (MvPolynomial I F)
    (monomialAction (I := I) (F := F) (d := d) (q := q)).range := by
  ext p; rw [invariant_iff]; change _ ↔ ∀ g : monomialAction.range, g.val p = p
  constructor
  · intro h g; obtain ⟨v, hv⟩ := g.property; rw [← hv]; exact h v.left v.right
  · intro h a π; exact h ⟨_, ⟨a, π⟩, rfl⟩

end ConstrainedMonomial
