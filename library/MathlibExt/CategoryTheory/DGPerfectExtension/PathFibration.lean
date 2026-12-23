/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.PathMaps

/-!
# The mapping path projection is a trivial fibration

The kernel of the projection to the second summand is contractible. Thus adding it to
a componentwise quasi-isomorphism gives a degreewise surjective quasi-isomorphism.
The coordinate calculation is adapted from `DGModuleStablePart`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open CochainComplex.HomComplex

namespace MathlibExt.DGPerfectExtension.Path
universe u
variable {k : Type u} [CommRing k] {C : DGCat k} (M N : RightModule k C)

private theorem snd_quasiIso (x : Cᵒᵖ) : QuasiIso (sndAt M N x) := by
  rw [quasiIso_iff]
  intro n
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, n = i + 1 := ⟨n - 1, by omega⟩
  rw [quasiIsoAt_iff' _ i _ (i + 1 + 1) (by simp) (by simp)]
  apply quasiIso_of_lifts
  · intro t ht w hw
    change T M N x (i + 1) at t
    change (pathComplex M N x).d (i + 1) (i + 1 + 1) t = 0 at ht
    change (V N x).d i (i + 1) w = t.2.1 at hw
    let u := t.2.2 ⟨i, rfl⟩
    have e := congrArg (fun v : T M N x (i + 1 + 1) => v.2.2 ⟨i + 1, rfl⟩) ht
    rw [path_d] at e
    change (pathD M N x (i + 1) t).2.2 ⟨i + 1, rfl⟩ = 0 at e
    rw [pathD_last M N t rfl, sub_eq_zero] at e
    refine ⟨(u, w, 0), ?_⟩
    change (pathComplex M N x).d i (i + 1) _ = t
    rw [path_d]
    refine term_ext M N (l := i) rfl e.symm hw ?_
    change u - (V M x).d _ _ 0 = u
    rw [map_zero, sub_zero]
  · intro v hv
    refine ⟨(sectionAt M N x).f (i + 1) v, ?_, rfl⟩
    change (pathComplex M N x).d _ _ _ = 0
    rw [← ConcreteCategory.comp_apply, (sectionAt M N x).comm, ConcreteCategory.comp_apply]
    exact (congrArg ((sectionAt M N x).f (i + 1 + 1)).hom hv).trans (map_zero _)

/-- Adding the contractible coordinate factors an objectwise quasi-isomorphism through a trivial
fibration. -/
theorem trivial (p : N ⟶ M) (hp : weak C p) : IsModuleTrivialFibration (projTo M N p) := by
  intro x
  rw [proj_component]
  let s := sectionAt M N x
  have hs : s ≫ sndAt M N x = 𝟙 _ := by ext1 i; rfl
  have hpy : QuasiIso (moduleComponent p x) := hp x
  have hsnd := snd_quasiIso M N x
  have hid : QuasiIso (s ≫ sndAt M N x) := hs ▸ inferInstanceAs (QuasiIso (𝟙 (V N x)))
  have hsec : QuasiIso s := quasiIso_of_comp_right s (sndAt M N x)
  constructor
  · have he : s ≫ (fstAt M N x + sndAt M N x ≫ moduleComponent p x) = moduleComponent p x := by
      ext1 i
      refine ModuleCat.hom_ext (LinearMap.ext fun v => zero_add _)
    exact (quasiIso_iff_comp_left s _).mp (he.symm ▸ hpy)
  · intro i v
    refine ⟨(v, 0, 0), ?_⟩
    change v + (moduleComponent p x).f i 0 = v
    rw [map_zero, add_zero]

/-- The inclusion of the second summand is a pointwise quasi-isomorphism. -/
theorem section_weak : weak C (sectionMap M N) := by
  intro x
  change QuasiIso (moduleComponent (sectionMap M N) x)
  rw [eval_section M N x]
  have h := snd_quasiIso M N x
  apply (quasiIso_iff_comp_right _ (sndAt M N x)).mp
  have e : sectionAt M N x ≫ sndAt M N x = 𝟙 _ := by ext1 i; rfl
  rw [e]
  infer_instance

end MathlibExt.DGPerfectExtension.Path
