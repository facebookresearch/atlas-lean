/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Basic.Complex.Basic

import Mathlib.RepresentationTheory.Maschke

@[expose] public section

open Representation

namespace MathlibExt.GroupTheory.MaschkeDecomposition

/-!
# Maschke's decomposition theorem

Every finite-dimensional complex representation of a finite group is equivalent
to a direct sum of irreducible representations.

Source: `v1/Atlas/AlgebraNotes`, Lecture 2, Maschke's theorem. The v1
formalization `CharacterTheory.maschke_irreducible_decomposition` in
`v1/Atlas/AlgebraNotes/code/Characters.lean` is left as an unproved placeholder
there; the proof below is independent of v1, via Maschke semisimplicity of the
`MonoidAlgebra ℂ G`-module `σ.asModule` and the semisimple decomposition into
simple submodules. Batch 15 (`RepresentationMultiplicity`) assumed such a
decomposition as an explicit hypothesis; this file proves that the decomposition
exists.

The index type is existentially quantified in the same universe as the carrier
`W`, with explicit `Fintype` and `DecidableEq` witnesses (Lean `∃` cannot bind
instances), matching the input shape of `RepresentationMultiplicity`.
-/

/-- Let `σ` be a complex representation of a group `G`, and let `S` be a simple submodule of the
`MonoidAlgebra ℂ G`-module `σ.asModule`. Then the subrepresentation of `σ` on `S` is irreducible:
its inclusion into `σ` is a `MonoidAlgebra ℂ G`-linear isomorphism onto `S`. -/
private theorem irreducible_toRepresentation_of_simple {G : Type*} [Group G]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W)
    {S : Submodule (MonoidAlgebra ℂ G) σ.asModule}
    (hS : IsSimpleModule (MonoidAlgebra ℂ G) ↥S) :
    (Subrepresentation.ofSubmodule' S).toRepresentation.IsIrreducible := by
  let T := Subrepresentation.ofSubmodule' S
  let f := IntertwiningMap.equivLinearMapAsModule T.toRepresentation σ
    ⟨T.toSubmodule.subtype, fun _ => rfl⟩
  have hf : LinearMap.range f = S := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [irreducible_iff_isSimpleModule_asModule]
  exact .congr ((LinearEquiv.ofInjective f Subtype.val_injective).trans (.ofEq _ _ hf))

universe u v

/-- **Maschke's theorem.** Every finite-dimensional complex representation $\sigma$ of a finite
group is equivalent to the direct sum of a finite family of irreducible subrepresentations of
$\sigma$. -/
theorem maschke_decomposition {G : Type v} [Group G] [Fintype G]
    {W : Type u} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (T : ι → Subrepresentation σ),
      (∀ i, (T i).toRepresentation.IsIrreducible) ∧
      Nonempty (Representation.Equiv σ
        (Representation.directSum (fun i => (T i).toRepresentation))) := by
  classical
  have hfinM : Module.Finite (MonoidAlgebra ℂ G) σ.asModule :=
    .of_restrictScalars_finite ℂ (MonoidAlgebra ℂ G) σ.asModule
  obtain ⟨s, e, hind, hsimple⟩ :=
    IsSemisimpleModule.exists_linearEquiv_dfinsupp (MonoidAlgebra ℂ G) σ.asModule
  have hfin : Finite s := WellFoundedGT.finite_of_iSupIndep ((sSupIndep_iff _).mp hind)
    fun m => Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) m)
  refine ⟨s, .ofFinite s, inferInstance, fun m => .ofSubmodule' m.1,
    fun m => irreducible_toRepresentation_of_simple σ (hsimple m), ⟨?_⟩⟩
  -- The `MonoidAlgebra ℂ G`-linear equivalence `e` is `ℂ`-linear and commutes with `G`.
  refine .mk (σ.asModuleEquiv.symm.trans (e.restrictScalars ℂ)) fun g => LinearMap.ext fun x =>
    DFinsupp.ext fun m => Subtype.ext ?_
  change (e (σ.asModuleEquiv.symm (σ g x)) m : σ.asModule) =
    σ g (σ.asModuleEquiv (e (σ.asModuleEquiv.symm x) m))
  rw [asModuleEquiv_symm_map_rho, map_smul]
  exact (single_smul σ 1 g _).trans (one_smul ℂ _)

end MathlibExt.GroupTheory.MaschkeDecomposition
