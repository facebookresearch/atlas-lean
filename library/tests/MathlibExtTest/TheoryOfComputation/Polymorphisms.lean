/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.Polymorphisms

/-!
# Tests for polymorphisms of the two-vertex edge template
-/

namespace MathlibExtTest.TheoryOfComputation.Polymorphisms

open MetaMathlibExt.Complexity.CSP

private abbrev edge : FinRelStruct := graphTemplate 2 [(0, 1)]

private theorem edge_wellFormed : TemplateWellFormed edge := by
  unfold edge graphTemplate TemplateWellFormed StructWellFormed SigWellFormed
  decide

private def swap (x : Fin 1 → Fin 2) : Fin 2 := if x 0 = 0 then 1 else 0

private theorem swap_hom : IsHom edge edge (unaryMap edge swap) := by
  unfold edge graphTemplate IsHom unaryMap swap
  decide

private theorem swap_pol : swap ∈ Pol edge 1 :=
  ((polymorphisms_clone_wanted edge edge_wellFormed).2.2.2.1 swap).mpr swap_hom

-- The unary correspondence recovers the endomorphism that swaps the vertices.
example : IsHom edge edge (unaryMap edge swap) :=
  ((polymorphisms_clone_wanted edge edge_wellFormed).2.2.2.1 swap).mp swap_pol

-- The second binary projection preserves the edge relation.
private theorem second_pol : (fun x => x 1) ∈ Pol edge 2 :=
  (polymorphisms_clone_wanted edge edge_wellFormed).2.1 2 (by decide) 1

-- Its encoded domain map is a homomorphism from the square of the template.
private theorem second_hom :
    IsHom (categoricalPower edge 2) edge (powerMap edge 2 (fun x => x 1)) :=
  ((polymorphisms_clone_wanted edge edge_wellFormed).1 2 (by decide) _).mp second_pol

example : (fun x => x 1) ∈ Pol edge 2 :=
  ((polymorphisms_clone_wanted edge edge_wellFormed).1 2 (by decide) _).mpr second_hom

-- Composing the swap with the second projection gives a binary polymorphism.
example : (fun x : Fin 2 → Fin 2 => if x 1 = 0 then (1 : Fin 2) else 0) ∈ Pol edge 2 :=
  (polymorphisms_clone_wanted edge edge_wellFormed).2.2.1
    1 2 (by decide) (by decide) swap (fun _ x => x 1) swap_pol (fun _ => second_pol)

private def diagonal : Set (Fin 2 → Fin edge.2.1) := {x | x 0 = x 1}

-- Two free variables are equal exactly when they share an existential witness.
private theorem diagonal_pp : PPDefinable edge 2 diagonal := by
  refine ⟨1, [.equal 0 2, .equal 1 2], fun x => ⟨?_, ?_⟩⟩
  · intro hx
    change x 0 = x 1 at hx
    refine ⟨fun _ => x 0, ?_⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · change x 0 = x 0
      rfl
    · change x 1 = x 0
      exact hx.symm
  · rintro ⟨y, hy⟩
    have h₀ := hy (.equal 0 2) (by simp)
    have h₁ := hy (.equal 1 2) (by simp)
    change x 0 = y 0 at h₀
    change x 1 = y 0 at h₁
    exact h₀.trans h₁.symm

example : Preserves edge 1 2 swap diagonal :=
  (polymorphisms_clone_wanted edge edge_wellFormed).2.2.2.2
    1 2 (by decide) swap diagonal swap_pol diagonal_pp

end MathlibExtTest.TheoryOfComputation.Polymorphisms
