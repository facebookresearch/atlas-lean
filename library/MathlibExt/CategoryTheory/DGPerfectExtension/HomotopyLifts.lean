/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.PathFibration
public import MathlibExt.CategoryTheory.DGPerfectExtension.RetractTransport

/-!
# Lifting through module quasi-isomorphisms up to homotopy

For a cofibrant right DG module `K` and a componentwise quasi-isomorphism `p : N ⟶ M`, every map
from `K` to `M` in the homotopy category factors through the class of `p` via a map from `K` to
`N`. A componentwise quasi-isomorphism between cofibrant modules is a homotopy equivalence.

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

variable {x y z : Cᵒᵖ} {p q n i j l : ℤ}
private def lastAt (x : Cᵒᵖ) : DGHom k (-1) (pathComplex M N x) (V M x) :=
  Cochain.mk fun i j h => ModuleCat.ofHom {
    toFun := fun t : T M N x i => t.2.2 ⟨j, by omega⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def last : DGHom k (-1) (pathModule M N) M := by
  refine (DGFunctor.dgHomEquiv k (pathModule M N) M (-1)).symm
    ⟨lastAt M N, DGFunctor.mem_natTransSubmodule.mpr ?_⟩
  apply (DGFunctor.isNatural_def (F := pathModule M N) (G := M) (η := lastAt M N)).mpr
  intro x y p m a h g
  refine Cochain.ext _ _ fun i j e => ?_
  erw [dgComp_v k _ _ h i (i + p) j rfl (by omega), Cochain.units_smul_v,
    dgComp_v k _ _ g i (i - 1) j (by omega) (by omega)]
  simp only [mul_neg, neg_mul, mul_one, one_mul, Int.negOnePow_neg, smul_smul,
    Int.units_mul_self, one_smul]
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  change T M N x i at t
  change p.negOnePow • (act (pathModule M N) a (show i + p = i + p by rfl) t :
    T M N y (i + p)).2.2 ⟨j, by omega⟩ =
      act M a (show i - 1 + p = j by omega) (t.2.2 ⟨i - 1, by omega⟩)
  rw [path_act M N, actionAt_last M N (i := i) _ _ _ (l := i - 1) (by omega), smul_smul,
    Int.units_mul_self, one_smul]

private theorem d_last (t : T M N x i) :
    ((DGFunctor.dgApp k 0 x (dgDifferential k (-1) (last M N)) : Cochain _ _ 0).v i i
      (add_zero i)) t = t.1 := by
  erw [DGFunctor.dgApp_dgDifferential k (last M N) x]
  unfold last
  generalize_proofs
  rw [DGFunctor.dgApp_dgHomEquiv_symm_apply, dgDifferential_linearHomComplex,
    δ_v _ _ rfl _ i i _ (i - 1) (i + 1) rfl rfl]
  simp only [show (-1 : ℤ) + 1 = 0 by rfl, Int.negOnePow_zero, one_smul]
  change (V M x).d (i - 1) i (t.2.2 ⟨i - 1, by omega⟩) +
    ((pathComplex M N x).d i (i + 1) t : T M N x (i + 1)).2.2 ⟨i, rfl⟩ = _
  rw [path_d M N]
  change _ + (pathD M N x i t).2.2 ⟨i, rfl⟩ = _
  rw [pathD_last M N t (l := i - 1) (by omega), add_sub_cancel]

private theorem last_boundary (p : N ⟶ M) : dgDifferential k (-1) (last M N) =
    (asCycle (projTo M N p)).val - (asCycle (snd M N ≫ p)).val := by
  apply DGFunctor.dgHom_ext k
  intro x
  change DGFunctor.dgApp k 0 x _ = DGFunctor.dgApp k 0 x (_ - _)
  rw [map_sub, asCycle_app, asCycle_app]
  apply Cochain.ext₀
  intro i
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  change T M N x i at t
  rw [Cochain.sub_v]
  change _ = (moduleComponent (projTo M N p) x).f i t - (moduleComponent (snd M N ≫ p) x).f i t
  rw [d_last M N t, proj_component, moduleComponent_comp, eval_snd M N x]
  exact (add_sub_cancel_right t.1 _).symm

open DGHomotopyCategory

/-- Every morphism of the degree-zero homotopy category has a closed representative. -/
theorem class_surjective {K K' : RightModule k C} (v : of k K ⟶ of k K') :
    ∃ a : K ⟶ K', (toH0 C).map a = v := by
  obtain ⟨g, hg, rfl⟩ := exists_homOf_eq k v
  let e := DGFunctor.homEquivDGCycles k K K'
  refine ⟨e.symm ⟨g, hg⟩, ?_⟩
  change homOf k (e _).val (e _).property = _
  rw [e.apply_symm_apply]

private theorem toH0_projTo (p : N ⟶ M) : (toH0 C).map (projTo M N p) =
    (toH0 C).map (snd M N) ≫ (toH0 C).map p := by
  rw [← Functor.map_comp]
  apply (homOf_eq_iff k _ _).mpr
  exact (mem_dgBoundaries k).mpr ⟨last M N, last_boundary M N p⟩

/-- A map from a cofibrant source lifts across a componentwise quasi-isomorphism up to homotopy. -/
theorem lift_class (K : DGDerivedModules k C) (p : N ⟶ M) (hp : weak C p)
    (v : (toH0 C).obj K.obj ⟶ (toH0 C).obj M) :
    ∃ u : (toH0 C).obj K.obj ⟶ (toH0 C).obj N, u ≫ (toH0 C).map p = v := by
  obtain ⟨a, rfl⟩ := class_surjective v
  obtain ⟨t, ht⟩ := K.property _ _ (projTo M N p) (trivial M N p hp) a
  refine ⟨(toH0 C).map t ≫ (toH0 C).map (snd M N), ?_⟩
  rw [Category.assoc, ← toH0_projTo, ← Functor.map_comp, ht]

/-- Componentwise quasi-isomorphisms between cofibrant modules are homotopy equivalences. -/
theorem isIso_of_weak (A B : DGDerivedModules k C) (p : A.obj ⟶ B.obj) (hp : weak C p) :
    IsIso ((toH0 C).map p) := by
  obtain ⟨q, hq⟩ := lift_class B.obj A.obj B p hp (𝟙 _)
  obtain ⟨b, rfl⟩ := class_surjective q
  have hb : weak C (b ≫ p) := by
    have eq := ((toH0 C).map_comp b p).trans (hq.trans (homOf_dgId k B.obj).symm)
    obtain ⟨h, hh⟩ := (mem_dgBoundaries k).mp ((homOf_eq_iff k _ _).mp eq)
    exact weak_of_boundary _ h hh
  have hbw : weak C b := by
    intro x
    have hf : QuasiIso (moduleComponent p x) := hp x
    apply (quasiIso_iff_comp_right (moduleComponent b x) (moduleComponent p x)).mp
    rw [← moduleComponent_comp]
    exact hb x
  obtain ⟨u, hu⟩ := lift_class A.obj B.obj A b hbw (𝟙 _)
  have he : u = (toH0 C).map p := by
    calc u = u ≫ ((toH0 C).map b ≫ (toH0 C).map p) := by rw [hq, Category.comp_id]
         _ = (toH0 C).map p := by rw [← Category.assoc, hu, Category.id_comp]
  exact ⟨(toH0 C).map b, he ▸ hu, hq⟩

/-- Maps from a cofibrant source lift across a backward localization generator by a raw module map.
-/
theorem lift_weak (K : DGDerivedModules k C) (p : N ⟶ M) (hp : weak C p) (a : K.obj ⟶ M) :
    ∃ b : K.obj ⟶ N, (loc C).map b ≫ (loc C).map p = (loc C).map a := by
  let Q := loc C
  have hs : IsIso (Q.map (sectionMap M N)) := (weak C).Q_inverts _ (section_weak M N)
  have e : Q.map (snd M N) ≫ Q.map p = Q.map (projTo M N p) := by
    apply (cancel_epi (Q.map (sectionMap M N))).mp
    rw [← Category.assoc, ← Q.map_comp, section_snd, Q.map_id, Category.id_comp,
      ← Q.map_comp, section_proj]
  obtain ⟨t, ht⟩ := K.property _ _ (projTo M N p) (trivial M N p hp) a
  refine ⟨t ≫ snd M N, ?_⟩
  change Q.map _ ≫ Q.map p = Q.map a
  rw [Q.map_comp, Category.assoc, e, ← Q.map_comp, ht]

end MathlibExt.DGPerfectExtension.Path
