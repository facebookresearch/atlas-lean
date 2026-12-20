/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.KroneckerCoefficient

/-! # Tests for symmetric-group Kronecker coefficients -/

open scoped BigOperators
open CharacterTheory Equiv Representation TabloidSpecht

namespace MathlibExtTest.RepresentationTheory

/-- The coefficient uses the third Specht action as the source of the intertwining maps. -/
example {n : ℕ} {α μ ν : YoungDiagram}
    (a : Fin n ≃ Cell α) (b : Fin n ≃ Cell μ) (c : Fin n ≃ Cell ν) :
    kroneckerCoefficient a b c =
      Module.finrank ℂ ((relabel ν c).IntertwiningMap ((relabel α a).tprod (relabel μ b))) := rfl

/-- The labelings can change independently, including when the third diagram changes role. -/
example {n : ℕ} {α μ ν : YoungDiagram}
    (a a' : Fin n ≃ Cell α) (b b' : Fin n ≃ Cell μ) (c c' : Fin n ≃ Cell ν) :
    kroneckerCoefficient a b c = kroneckerCoefficient c' a' b' := by
  rw [kroneckerCoefficient_eq_of_relabel a a' b b' c c']
  exact (kroneckerCoefficient_swap_right a' b' c').trans
    (kroneckerCoefficient_swap_left a' c' b')

private instance : IsEmpty (Cell (⊥ : YoungDiagram)) :=
  ⟨fun x => YoungDiagram.notMem_bot x.val x.property⟩

private noncomputable def emptyLabels : Fin 0 ≃ Cell (⊥ : YoungDiagram) :=
  Equiv.equivOfIsEmpty _ _

private theorem emptySpecht_finrank : Module.finrank ℂ (Specht (⊥ : YoungDiagram)) = 1 := by
  classical
  let d : YoungDiagram := ⊥
  have onlyPerm (p : Perm (Cell d)) : p = 1 := Equiv.ext fun x => isEmptyElim x
  have onlyColumn (p : diagramColumnGroup d) : p = 1 := Subtype.ext (onlyPerm p.val)
  have hp : polytabloid d = EuclideanSpace.single (baseTabloid d) 1 := by
    unfold polytabloid
    rw [Finset.sum_eq_single (1 : diagramColumnGroup d)]
    · simp
    · intro p _ h
      exact (h (onlyColumn p)).elim
    · simp
  have hn : polytabloid d ≠ 0 := by
    intro h
    have hz := congrArg (fun v : TabloidSpace d => v (baseTabloid d)) (hp.symm.trans h)
    simp at hz
  change Module.finrank ℂ (Submodule.span ℂ (Set.range
    (fun p ↦ tabloidRepresentation d p (polytabloid d)))) = 1
  have horbit : Set.range (fun p ↦ tabloidRepresentation d p (polytabloid d)) =
      {polytabloid d} := by
    ext v
    constructor
    · rintro ⟨p, rfl⟩
      simp [onlyPerm p]
    · intro h
      refine ⟨1, ?_⟩
      simpa using (Set.mem_singleton_iff.mp h).symm
  rw [horbit, finrank_span_singleton hn]

/-- The zero-cell representation is trivial of dimension one, so its triple coefficient is one. -/
example : kroneckerCoefficient emptyLabels emptyLabels emptyLabels = 1 := by
  classical
  apply Nat.cast_injective (R := ℂ)
  rw [kroneckerCoefficient_eq_character_sum, Finset.sum_eq_single (1 : Perm (Fin 0))]
  · simp [Representation.char_one, emptySpecht_finrank]
  · intro p _ h
    exact (h (Equiv.ext fun x => x.elim0)).elim
  · simp

end MathlibExtTest.RepresentationTheory
