/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import MathlibExt.Topology.Sheaves.Godement

/-!
# Tests for the acyclicity of flasque sheaves
-/

@[expose] public section

open CategoryTheory Limits TopCat TopologicalSpace MathlibExt.Topology.Sheaves

namespace MathlibExtTest.Topology.Sheaves.FlasqueAcyclic

variable {X : TopCat.{0}}

-- An injective sheaf is flasque, hence has vanishing `H¹`.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [Injective F] : TopCat.Sheaf.IsFlasque F :=
  injective_isFlasque F

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [Injective F] : Subsingleton (CategoryTheory.Sheaf.H F 1) :=
  haveI := injective_isFlasque F
  subsingleton_sheafH_one_of_isFlasque F

-- The main theorem: a flasque sheaf is acyclic in every positive degree.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [TopCat.Sheaf.IsFlasque F] (n : ℕ) : Subsingleton (CategoryTheory.Sheaf.H F (n + 1)) :=
  subsingleton_sheafH_succ_of_isFlasque n F

-- A flasque sheaf has a flasque shift resolution, its own Godement tower.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [TopCat.Sheaf.IsFlasque F] : FlasqueShiftResolution (X := X) F :=
  flasqueShiftResolution_of_isFlasque F

-- The Godement sheaf of any sheaf is flasque, and the unit into it is a monomorphism.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    TopCat.Sheaf.IsFlasque (godementSheaf F) :=
  godementSheaf_isFlasque F

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    Mono (godementUnit F) :=
  godementUnit_mono F

-- The Godement complex is short exact with flasque middle term.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (n : ℕ) :
    (godementComplex F n).ShortExact :=
  godementComplex_shortExact F n

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (n : ℕ) :
    TopCat.Sheaf.IsFlasque (godementComplex F n).X₂ :=
  godementComplex_isFlasque_middle F n

-- The connecting isomorphism for an acyclic middle term is the connecting map, and in degree zero
-- the connecting map on sections over a terminal object is the connecting map on `H⁰`.
example {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) {n : ℕ} (hn : 1 ≤ n)
    (hA : ∀ k : ℕ, Subsingleton (CategoryTheory.Sheaf.H S.X₂ (k + 1)))
    (x : CategoryTheory.Sheaf.H S.X₃ n) :
    deltaAddEquivOfAcyclicMiddle hS hn hA x = CategoryTheory.Sheaf.H.δ hS n (n + 1) rfl x :=
  rfl

example {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) {T : Opens X} (hT : IsTerminal T) (x : ↥(S.X₃.obj.obj (Opposite.op T))) :
    deltaZero hS hT x =
      CategoryTheory.Sheaf.H.δ hS 0 1 rfl ((CategoryTheory.Sheaf.H.equiv₀ S.X₃ hT).symm x) :=
  rfl

-- The description of `H¹` as a quotient of sections sends the class of a section to its image
-- under the degree-zero connecting map, and the kernel is the range of `S.g`.
example {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) {T : Opens X} (hT : IsTerminal T)
    (hA : Subsingleton (CategoryTheory.Sheaf.H S.X₂ 1)) (x : ↥(S.X₃.obj.obj (Opposite.op T))) :
    sheafHOneAddEquivQuotientSections hS hT hA (QuotientAddGroup.mk x) = deltaZero hS hT x :=
  rfl

example {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) {T : Opens X} (hT : IsTerminal T) (a : ↥(S.X₂.obj.obj (Opposite.op T))) :
    deltaZero hS hT (S.g.hom.app (Opposite.op T) a) = 0 :=
  (mem_ker_deltaZero_iff hS hT _).2 ⟨a, rfl⟩

-- The embedding of a sheaf into an injective sheaf: its first term is the sheaf, its middle term is
-- injective, and it is short exact.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    (injectiveShortComplex F).X₁ = F :=
  rfl

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    Injective (injectiveShortComplex F).X₂ :=
  inferInstanceAs (Injective (Injective.under F))

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    (injectiveShortComplex F).ShortExact :=
  injectiveShortComplex_shortExact F

-- Sections correspond to morphisms out of the representing objects, and the representing sheaves
-- of an inclusion of open sets are related by a monomorphism.
example (G : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}) (W : Opens X) (s : ↥(G.obj (Opposite.op W))) :
    presheafSectionEquiv W G (presheafHomFromSection W G s) = s :=
  (presheafSectionEquiv W G).apply_symm_apply s

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (W : Opens X)
    (s : ↥(F.obj.obj (Opposite.op W))) :
    repHomEquiv F W ((repHomEquiv F W).symm s) = s :=
  (repHomEquiv F W).apply_symm_apply s

example {V W : Opens X} (f : V ⟶ W) : Mono (repMap (X := X) f) :=
  repMap_mono f

-- The Godement tower starts at the sheaf itself, each stage is the cokernel of the Godement unit
-- of the previous one, and the third term of the `n`-th Godement complex is the next stage.
example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    godementStage F 0 = F :=
  rfl

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (n : ℕ) :
    godementStage F (n + 1) = cokernel (godementUnit (godementStage F n)) :=
  rfl

example (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (n : ℕ) :
    (godementComplex F n).X₃ = godementStage F (n + 1) :=
  rfl

end MathlibExtTest.Topology.Sheaves.FlasqueAcyclic
