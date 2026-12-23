/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Topology.Homotopy.Basic
import MathlibExt.Topology.Convenient.StdSimplexMarginals
import MathlibExt.Topology.Convenient.StdSimplexProductCellGluing

/-!
# Geometric realization of simplicial homotopies

A homotopy `X ⊗ Δ[1] ⟶ Y` between maps `f` and `g` of simplicial sets induces a homotopy between
the geometric realizations of `f` and `g` (`SSet.Homotopy.homotopic_toTop`). This is the
counterpart, for the geometric realization, of `TopCat.Homotopy.toSSet`.

## Implementation notes

The construction does not use that the geometric realization commutes with products. A map
`H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T` gives, for every simplex of `X`, a continuous map on the
corresponding prism, obtained by gluing the values of `H` on the affine shuffle cells. This yields a
map from `X` to the singular simplicial set of the space of paths of `T`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial Convexity

universe u

namespace SSet

section prism

variable {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)

private def cylinderSimplex {n : ℕ} (x : X _⦋n⦌) {q : ℕ}
    (c : Fin (q + 1) →o Fin (n + 1) × Fin (1 + 1)) : (X ⊗ Δ[1] : SSet.{u}) _⦋q⦌ :=
  (X.map (SimplexCategory.mkHom (OrderHom.fst.comp c)).op x,
    stdSimplex.objEquiv.symm (SimplexCategory.mkHom (OrderHom.snd.comp c)))

private lemma cylinderSimplex_comp {n : ℕ} (x : X _⦋n⦌) {q q' : ℕ}
    (θ : Fin (q + 1) →o Fin (q' + 1)) (c : Fin (q' + 1) →o Fin (n + 1) × Fin (1 + 1)) :
    cylinderSimplex x (c.comp θ) =
      (X ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.mkHom θ).op (cylinderSimplex x c) := by
  refine Prod.ext ?_ rfl
  change X.map _ x = X.map _ (X.map _ x)
  rw [← Functor.map_comp_apply]
  rfl

private def cellMap {n : ℕ} (x : X _⦋n⦌) (q : ℕ) (c : Fin (q + 1) →o Fin (n + 1) × Fin (1 + 1)) :
    C(StdSimplex ℝ (Fin (q + 1)), T) :=
  T.toSSetObjEquiv (op ⦋q⦌) (H.app (op ⦋q⦌) (cylinderSimplex x c))

private lemma cellMap_comp {n : ℕ} (x : X _⦋n⦌) {q q' : ℕ} (θ : Fin (q + 1) →o Fin (q' + 1))
    (c : Fin (q' + 1) →o Fin (n + 1) × Fin (1 + 1)) (v : StdSimplex ℝ (Fin (q + 1))) :
    cellMap H x q (c.comp θ) v = cellMap H x q' c (v.map θ) := by
  rw [cellMap, cylinderSimplex_comp, NatTrans.naturality_apply]
  rfl

private def shuffleHom {n m : ℕ} (S : ProdSimplexShuffle n m) :
    Fin (n + m + 1) →o Fin (n + 1) × Fin (m + 1) :=
  ⟨fun t => (S.projA t, S.projB t), fun _ _ h => ⟨S.monoA h, S.monoB h⟩⟩

private def shuffleCover (n : ℕ) :
    C(Σ _ : ProdSimplexShuffle n 1, StdSimplex ℝ (Fin (n + 1 + 1)),
      StdSimplex ℝ (Fin (n + 1)) × StdSimplex ℝ (Fin (1 + 1))) :=
  ⟨shuffleGluingCoverMap n 1, continuous_shuffleGluingCoverMap n 1⟩

private def shuffleValues {n : ℕ} (x : X _⦋n⦌) :
    C(Σ _ : ProdSimplexShuffle n 1, StdSimplex ℝ (Fin (n + 1 + 1)), T) :=
  ⟨fun s => cellMap H x (n + 1) (shuffleHom s.1) s.2,
    continuous_sigma fun S => (cellMap H x (n + 1) (shuffleHom S)).continuous⟩

private lemma isQuotientMap_shuffleCover (n : ℕ) : Topology.IsQuotientMap (shuffleCover n) :=
  isQuotientMap_shuffleGluingCoverMap n 1

private lemma cellMap_eq_of_shuffleCell_eq {n : ℕ} (x : X _⦋n⦌) (S : ProdSimplexShuffle n 1)
    (v : StdSimplex ℝ (Fin (n + 1 + 1))) {q : ℕ} (c : Fin (q + 1) →o Fin (n + 1) × Fin (1 + 1))
    (w : StdSimplex ℝ (Fin (q + 1)))
    (h : shuffleCell S v = (w.map (fun t => (c t).1), w.map (fun t => (c t).2))) :
    cellMap H x (n + 1) (shuffleHom S) v = cellMap H x q c w :=
  StdSimplex.eq_of_map_eq (fun q c v => cellMap H x q c v)
    (fun θ c v => cellMap_comp H x θ c v) _ _ _ _
    (StdSimplex.map_prod_eq_of_marginals S.monoA S.monoB (OrderHom.monotone (OrderHom.fst.comp c))
      (OrderHom.monotone (OrderHom.snd.comp c)) (congrArg Prod.fst h) (congrArg Prod.snd h))

private lemma shuffleValues_factorsThrough {n : ℕ} (x : X _⦋n⦌) :
    Function.FactorsThrough (shuffleValues H x) (shuffleCover n) := fun ⟨S, v⟩ ⟨S', v'⟩ h =>
  cellMap_eq_of_shuffleCell_eq H x S v (shuffleHom S') v' h

private def prismMap {n : ℕ} (x : X _⦋n⦌) :
    C(StdSimplex ℝ (Fin (n + 1)) × StdSimplex ℝ (Fin (1 + 1)), T) :=
  (isQuotientMap_shuffleCover n).lift (shuffleValues H x) (shuffleValues_factorsThrough H x)

private lemma prismMap_apply {n : ℕ} (x : X _⦋n⦌) {q : ℕ}
    (c : Fin (q + 1) →o Fin (n + 1) × Fin (1 + 1)) (v : StdSimplex ℝ (Fin (q + 1))) :
    prismMap H x (v.map (fun t => (c t).1), v.map (fun t => (c t).2)) = cellMap H x q c v := by
  obtain ⟨⟨S, v'⟩, h⟩ := surjective_shuffleGluingCoverMap n 1
    (v.map (fun t => (c t).1), v.map (fun t => (c t).2))
  rw [← h]
  refine (ContinuousMap.congr_fun ((isQuotientMap_shuffleCover n).lift_comp (shuffleValues H x)
    (shuffleValues_factorsThrough H x)) ⟨S, v'⟩).trans ?_
  exact cellMap_eq_of_shuffleCell_eq H x S v' c v h

private lemma prismMap_map {n m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) (s : StdSimplex ℝ (Fin (1 + 1))) :
    prismMap H (X.map (SimplexCategory.mkHom θ).op x) (w, s) = prismMap H x (w.map θ, s) := by
  obtain ⟨⟨S, v⟩, h⟩ := surjective_shuffleGluingCoverMap m 1 (w, s)
  have h' : shuffleCell S v = (w, s) := h
  have h₁ : w = v.map (fun t => (shuffleHom S t).1) := (congrArg Prod.fst h').symm
  have h₂ : s = v.map (fun t => (shuffleHom S t).2) := (congrArg Prod.snd h').symm
  let c : Fin (m + 1 + 1) →o Fin (n + 1) × Fin (1 + 1) :=
    ⟨fun t => (θ (shuffleHom S t).1, (shuffleHom S t).2), fun a b hab =>
      ⟨θ.monotone ((shuffleHom S).monotone hab).1, ((shuffleHom S).monotone hab).2⟩⟩
  rw [h₁, h₂, prismMap_apply, StdSimplex.map_map]
  refine Eq.trans ?_ (prismMap_apply H x c v).symm
  refine congrArg (fun z => T.toSSetObjEquiv (op ⦋m + 1⦌) (H.app (op ⦋m + 1⦌) z) v)
    (Prod.ext ?_ rfl)
  change X.map _ (X.map _ x) = X.map _ x
  rw [← Functor.map_comp_apply]
  rfl

private lemma prismMap_single {n : ℕ} (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) (i : Fin 2) :
    prismMap H x (w, .single i) = cellMap H x n
      ⟨fun t => (t, i), fun _ _ h => ⟨h, le_rfl⟩⟩ w := by
  rw [← prismMap_apply]
  refine congrArg _ (Prod.ext ?_ ?_)
  · exact (StdSimplex.map_id w).symm
  · exact (StdSimplex.map_const w i).symm

private def toPathSpace : X ⟶ TopCat.toSSet.obj (TopCat.of C(unitInterval, T)) where
  app n := ↾fun x => (TopCat.toSSetObjEquiv (TopCat.of C(unitInterval, T)) n).symm
    (((prismMap H (n := n.unop.len) x).comp
      (ContinuousMap.prodMap (ContinuousMap.id _)
        ⟨StdSimplex.homeomorphI.symm, by fun_prop⟩)).curry)
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply (TopCat.toSSetObjEquiv (TopCat.of C(unitInterval, T)) m).injective
    ext w s
    exact prismMap_map H (n := n.unop.len) (m := m.unop.len) f.unop.toOrderHom x w _

private def evalPath (T : TopCat.{u}) (t : unitInterval) : TopCat.of C(unitInterval, T) ⟶ T :=
  TopCat.ofHom ⟨fun p => p t, by fun_prop⟩

private lemma toPathSpace_zero :
    toPathSpace H ≫ TopCat.toSSet.map (evalPath T 0) = ι₀ ≫ H := by
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  apply (TopCat.toSSetObjEquiv T (op ⦋n⦌)).injective
  ext w
  change prismMap H x (w, StdSimplex.homeomorphI.symm 0) = _
  rw [show StdSimplex.homeomorphI.symm 0 = .single 0 from by
    rw [Homeomorph.symm_apply_eq]; exact StdSimplex.homeomorphI_single_zero.symm, prismMap_single]
  refine congrArg (fun z => T.toSSetObjEquiv (op ⦋n⦌) (H.app (op ⦋n⦌) z) w) (Prod.ext ?_ rfl)
  exact X.map_id_apply _ x

private lemma toPathSpace_one :
    toPathSpace H ≫ TopCat.toSSet.map (evalPath T 1) = ι₁ ≫ H := by
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  apply (TopCat.toSSetObjEquiv T (op ⦋n⦌)).injective
  ext w
  change prismMap H x (w, StdSimplex.homeomorphI.symm 1) = _
  rw [show StdSimplex.homeomorphI.symm 1 = .single 1 from by
    rw [Homeomorph.symm_apply_eq]; exact StdSimplex.homeomorphI_single_one.symm, prismMap_single]
  refine congrArg (fun z => T.toSSetObjEquiv (op ⦋n⦌) (H.app (op ⦋n⦌) z) w) (Prod.ext ?_ rfl)
  exact X.map_id_apply _ x

end prism

/- If two maps `f` and `g` of simplicial sets are homotopic (through a homotopy parametrized by
`Δ[1]`), then their geometric realizations are homotopic. -/
theorem Homotopy.homotopic_toTop {X Y : SSet.{u}} {f g : X ⟶ Y} (h : Homotopy f g) :
    ContinuousMap.Homotopic (toTop.map f).hom (toTop.map g).hom := by
  let H := h.h ≫ sSetTopAdj.unit.app Y
  let F := (sSetTopAdj.homEquiv X (TopCat.of C(unitInterval, toTop.obj Y))).symm (toPathSpace H)
  have hF (t : unitInterval) : F ≫ evalPath _ t =
      (sSetTopAdj.homEquiv X _).symm (toPathSpace H ≫ TopCat.toSSet.map (evalPath _ t)) :=
    (sSetTopAdj.homEquiv_naturality_right_symm _ _).symm
  have hf (f : X ⟶ Y) :
      (sSetTopAdj.homEquiv X _).symm (f ≫ sSetTopAdj.unit.app Y) = toTop.map f := by
    rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit]
    exact sSetTopAdj.unit.naturality f
  have h₀ : F ≫ evalPath _ 0 = toTop.map f := by
    rw [hF, toPathSpace_zero, ← Category.assoc, h.h₀, hf]
  have h₁ : F ≫ evalPath _ 1 = toTop.map g := by
    rw [hF, toPathSpace_one, ← Category.assoc, h.h₁, hf]
  exact ⟨⟨⟨fun p => F.hom p.2 p.1, by
      have : Continuous (Function.uncurry fun (x : toTop.obj X) (t : unitInterval) => F.hom x t) :=
        ContinuousMap.continuous_uncurry_of_continuous F.hom
      exact this.comp continuous_swap⟩,
    fun x => ConcreteCategory.congr_hom h₀ x, fun x => ConcreteCategory.congr_hom h₁ x⟩⟩

end SSet
