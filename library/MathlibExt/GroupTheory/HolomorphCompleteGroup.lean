/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-!
# The holomorph of a complete group

The holomorph of a group `G` is the semidirect product `Hol(G) = G ⋊ Aut(G)`, in which an
automorphism acts on `G` by evaluation; in Lean, `G ⋊[MonoidHom.id (MulAut G)] MulAut G`. If `G`
is complete (its center is trivial and every automorphism is inner), then `Hol(G) ≅ G × G`.

For complete `G`, `a ↦ (g ↦ a g a⁻¹)` is an isomorphism `G ≃* Aut(G)`; writing `a_φ` for the
element with `φ = (g ↦ a_φ g a_φ⁻¹)`, the map `(g, φ) ↦ (g a_φ, a_φ)` is an isomorphism
`Hol(G) ≃* G × G`.

## Main results

* `SemidirectProduct.nonempty_holomorph_mulEquiv_prod_of_complete`

## References

* P. J. Cameron, *Notes on finite group theory*, October 2013, Exercise 3.5, p. 78, and its
  solution, pp. 98–99, https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf.
-/

@[expose] public section

namespace SemidirectProduct

/-- **The holomorph of a complete group.** Let `G` be a group whose center is trivial and all of
whose automorphisms are inner. Then its holomorph `G ⋊ Aut(G)`, the semidirect product in which an
automorphism acts on `G` by evaluation, is isomorphic to the direct product `G × G`.

Source: P. J. Cameron, *Notes on finite group theory*, October 2013, Exercise 3.5, p. 78, and its
solution, pp. 98–99, https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf; the proof is
derived here. -/
theorem nonempty_holomorph_mulEquiv_prod_of_complete {G : Type*} [Group G]
    (hZ : Subgroup.center G = ⊥) (hinn : ∀ φ : MulAut G, ∃ a : G, φ = MulAut.conj a) :
    Nonempty (G ⋊[MonoidHom.id (MulAut G)] MulAut G ≃* G × G) := by
  have hinj : Function.Injective (MulAut.conj : G →* MulAut G) := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have hmem : a ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g => by
      have h := congrArg (fun φ : MulAut G => φ g) ha
      simp only [MulAut.conj_apply, MulAut.one_apply] at h
      calc g * a = a * g * a⁻¹ * a := by rw [h]
        _ = a * g := by group
    rw [hZ, Subgroup.mem_bot] at hmem
    exact hmem
  have hsurj : Function.Surjective (MulAut.conj : G →* MulAut G) := fun φ =>
    (hinn φ).imp fun _ h => h.symm
  let e : G ≃* MulAut G := MulEquiv.ofBijective MulAut.conj ⟨hinj, hsurj⟩
  have he : ∀ φ : MulAut G, ∀ h : G, φ h = e.symm φ * h * (e.symm φ)⁻¹ := by
    intro φ h
    conv_lhs => rw [← e.apply_symm_apply φ]
    rfl
  exact ⟨{ toFun := fun x => (x.left * e.symm x.right, e.symm x.right)
           invFun := fun y => ⟨y.1 * y.2⁻¹, e y.2⟩
           left_inv := fun x => by ext <;> simp
           right_inv := fun y => by ext <;> simp
           map_mul' := fun x y => by
             ext
             · simp only [mul_left, mul_right, map_mul, MonoidHom.id_apply, Prod.fst_mul, he]
               group
             · simp [map_mul] }⟩

end SemidirectProduct
