/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.Fintype.OfMap
import MathlibExt.GroupTheory.FreeGroup.Automorphism.Substitution

/-!
# Tests for triangular covers from substitutions

The substitution inverts one letter and erases the other. It is not an automorphism of the
ambient free group, but it carries the inversion automorphism on the surviving cyclic factor.
-/

namespace MathlibExtTest.GroupTheory.FreeGroup.Automorphism

open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

private def images : Bool → List (Bool × Bool)
  | false => []
  | true => [(true, false)]

private def counts : Matrix Bool Bool ℕ :=
  Matrix.of fun x y => ((images x).map Prod.fst).count y

private theorem counts_sq : counts * counts = counts := by
  ext i j
  cases i <;> cases j <;> decide

private noncomputable def reverseGenerator : MulAut (FreeGroup Unit) :=
  let f : FreeGroup Unit →* FreeGroup Unit := FreeGroup.lift fun i => (FreeGroup.of i)⁻¹
  have hi : f.comp f = MonoidHom.id _ := by ext; simp [f]
  have hh : Function.Involutive f := fun x => DFunLike.congr_fun hi x
  MulEquiv.ofBijective f hh.bijective

example : ∃ d : ℕ, 0 < d ∧ TriangularCover (reverseGenerator ^ d) := by
  let j := FreeGroup.map (fun _ : Unit => true)
  apply FreeGroup.exists_triangularCover_of_polynomial_substitution reverseGenerator images j
  · exact FreeGroup.map_injective (fun _ _ _ => Subsingleton.elim ..)
  · have he : j.comp reverseGenerator.toMonoidHom =
        (FreeGroup.lift fun i => FreeGroup.mk (images i)).comp j := by
      apply FreeGroup.ext_hom
      intro i
      change j (FreeGroup.lift (fun t : Unit => (FreeGroup.of t)⁻¹) (FreeGroup.of i)) = _
      simp [j, images, FreeGroup.mk_eq_inv_of]
    exact DFunLike.congr_fun he
  · intro i
    refine ⟨1, 0, fun n => ?_⟩
    change (counts ^ n) i i ≤ 1 * (n + 1) ^ 0
    cases n with
    | zero => simp
    | succ n =>
      rw [IsIdempotentElem.pow_succ_eq n counts_sq, pow_zero, one_mul]
      cases i <;> decide

-- No nonempty-alphabet hypothesis is needed.
example : ∃ d : ℕ, 0 < d ∧ TriangularCover ((1 : MulAut (FreeGroup Empty)) ^ d) := by
  apply FreeGroup.exists_triangularCover_of_polynomial_substitution 1 (fun _ : Empty => [])
    (MonoidHom.id _) Function.injective_id
  · have he : (FreeGroup.lift fun _ : Empty => FreeGroup.mk ([] : List (Empty × Bool))) =
        MonoidHom.id _ := by ext i; cases i
    simp [he]
  · intro i; cases i

end MathlibExtTest.GroupTheory.FreeGroup.Automorphism
