/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.PrismaticAlgebraModelsPrismaticIsComplete

/-!
# Tests for derived completeness of relative prismatic cohomology

The formal spectrum of the residue ring of a prism satisfies the hypotheses, and derived
completeness gives the vanishing of maps out of the localizations at `p` and at the elements of the
ideal of the prism. The last examples check, on the integers, the map which expresses completeness
along an element and the addition of Witt vectors of length two.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.PrismaticAlgebraModelsPrismaticIsComplete

open CategoryTheory
open MathlibExt.RingTheory
open MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.RingTheory.DerivedAdicCompleteness
open MathlibExt.AlgebraicGeometry.RelativePrismaticCohomology
open MathlibExt.AlgebraicGeometry.PadicFormalSchemes
open WantedExt.AlgebraicGeometry.PrismaticAlgebraModels
open _root_.AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

section

variable (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)

-- The formal spectrum of the residue ring is smooth over itself.
example [HasDerivedSections p P (Spf p P.ring P.ideal)] :
    IsComplete P.ring (completionIdeal p P.ideal) (prismatic p P (Spf p P.ring P.ideal)) :=
  prismaticIsComplete p P _ fun n => by
    change Smooth (𝟙 ((spfDiagram p P.ring P.ideal).obj n))
    infer_instance

variable (X : FormalScheme p P.ring P.ideal) [HasDerivedSections p P X]
  (h : ∀ n : ℕ, Smooth (X.structureMap.app n))

include h

example : IsCompleteAt P.ring (prismatic p P X) (p : P.ring) :=
  prismaticIsComplete p P X h _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

example (i : P.ring) (hi : i ∈ P.ideal) (n : ℤ)
    (g : (localizationObject P.ring i)⟦n⟧ ⟶ prismatic p P X) : g = 0 :=
  prismaticIsComplete p P X h i (Ideal.mem_sup_right hi) n g

end

-- Completeness along `0` is no condition.
example (M : Type) [AddCommGroup M] : Function.Bijective (milnor (0 : ℤ) M) := by
  have h : milnor (0 : ℤ) M = LinearMap.id := by
    ext x k
    simp [milnor_apply]
  rw [h]
  exact Function.bijective_id

-- Constant sequences show that the integers are not complete along `1`.
example : ¬ Function.Injective (milnor (1 : ℤ) ℤ) := by
  intro h
  have h0 : milnor (1 : ℤ) ℤ (fun _ => 1) = milnor (1 : ℤ) ℤ 0 := by
    funext k
    simp [milnor_apply]
  exact one_ne_zero (congrFun (h h0) 0)

-- The second component of `1 + 1` is `δ 2 = -1` for the prime `2`.
example : (1 : WittTwo 2 ℤ) + 1 = ⟨2, -1⟩ := by
  have h := map_add (WittTwo.ofDelta (p := 2) (RingHom.id ℤ)) 1 1
  rw [map_one] at h
  rw [← h]
  apply WittTwo.ext
  · rfl
  · change DeltaRing.delta 2 (1 + 1 : ℤ) = -1
    rw [DeltaRing.delta_int]
    norm_num

end MathlibExtTest.AlgebraicGeometry.PrismaticAlgebraModelsPrismaticIsComplete
