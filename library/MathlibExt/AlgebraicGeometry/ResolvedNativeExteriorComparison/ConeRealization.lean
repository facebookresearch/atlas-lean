/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Evaluation
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Contracting the realization of a coinduced algebra

For any commutative algebra over a commutative base ring and any simplex, the underlying
simplicial set of the coinduced algebra has contractible realization. Prepending a zero
vertex gives cones compatible with restrictions. Linear interpolation in barycentric
coordinates yields paths, which the realization–singular adjunction glues.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory Opposite Convexity
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped Simplicial unitInterval

universe u

variable {k : Type u} [CommRing k] {B : CommAlgCat.{u} k}
    {n m l : SimplexCategory}

private abbrev up (m : SimplexCategory) := ⦋m.len + 1⦌

private def tailIn (m : SimplexCategory) : m ⟶ up m := SimplexCategory.δ 0

private def erase (m : SimplexCategory) : up m ⟶ m := SimplexCategory.σ 0

private def extend (f : l ⟶ m) : up l ⟶ up m :=
  SSet.Augmented.StandardSimplex.shift (f ≫ tailIn m)

private lemma extend_zero (f : l ⟶ m) : extend f 0 = 0 := rfl

private lemma extend_succ (f : l ⟶ m) (i : Fin (l.len + 1)) :
    extend f i.succ = (f i).succ := rfl

private lemma erase_succ (i : Fin (m.len + 1)) : erase m i.succ = i :=
  Fin.predAbove_zero_succ

private def prepend (x : (n ⟶ m) → B) (g : n ⟶ up m) : B :=
  if g 0 = 0 then 0 else x (g ≫ erase m)

private lemma prepend_tail (x : (n ⟶ m) → B) (g : n ⟶ m) :
    prepend x (g ≫ tailIn m) = x g := by
  have hn : (g ≫ tailIn m) 0 ≠ 0 := Fin.succ_ne_zero _
  rw [prepend, ite_eq_right hn]
  apply congrArg x
  apply SimplexCategory.Hom.ext
  exact DFunLike.ext _ _ fun i => erase_succ (m := m) (g i)

private lemma prepend_map (x : (n ⟶ m) → B) (f : l ⟶ m) (g : n ⟶ up l) :
    prepend (fun a : n ⟶ l => x (a ≫ f)) g = prepend x (g ≫ extend f) := by
  by_cases h : g 0 = 0
  · have he : (g ≫ extend f) 0 = 0 := by
      change extend f (g 0) = 0
      rw [h, extend_zero]
    rw [prepend, prepend, ite_eq_left h, ite_eq_left he]
  have hn (i) : g i ≠ 0 := fun e =>
    h (le_antisymm ((g.toOrderHom.monotone (Fin.zero_le i)).trans_eq e) (Fin.zero_le _))
  have he : (g ≫ extend f) 0 ≠ 0 := by
    change extend f (g 0) ≠ 0
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero h
    rw [hj, extend_succ]
    exact Fin.succ_ne_zero _
  rw [prepend, prepend, ite_eq_right h, ite_eq_right he]
  apply congrArg x
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  change f (erase l (g i)) = erase m (extend f (g i))
  obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero (hn i)
  rw [hj, extend_succ, erase_succ, erase_succ]

private abbrev simplex (m : SimplexCategory) := StdSimplex ℝ (Fin (m.len + 1))

private def conePoint (m : SimplexCategory) (z : simplex m) (t : I) : simplex (up m) where
  weights := Finsupp.single 0 (1 - (t : ℝ)) + (t : ℝ) • (z.map (tailIn m)).weights
  nonneg := add_nonneg (by simpa using sub_nonneg.mpr t.2.2)
    (smul_nonneg t.2.1 (z.map (tailIn m)).nonneg)
  total := by
    simp [Finsupp.sum_fintype, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finsupp.single_apply, -StdSimplex.weights_map]

private lemma conePoint_continuous (m : SimplexCategory) :
    Continuous (fun z : simplex m × I => conePoint m z.1 z.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_def, conePoint, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  split <;> fun_prop

private lemma conePoint_map (f : l ⟶ m) (z : simplex l) (t : I) :
    conePoint m (z.map f) t = (conePoint l z t).map (extend f) := by
  have he : (tailIn m : _ → _) ∘ f = (extend f : _ → _) ∘ tailIn l := rfl
  apply StdSimplex.ext
  simp only [conePoint, StdSimplex.weights_map, Finsupp.mapDomain_add, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single, extend_zero, ← Finsupp.mapDomain_comp, he]

private abbrev X (n : SimplexCategory) (B : CommAlgCat.{u} k) :=
  (underlying k).obj (coinduced n B)

private abbrev space (n : SimplexCategory) (B : CommAlgCat.{u} k) :=
  SSet.toTop.obj (X n B)

private def cell (m : SimplexCategory) (x : (n ⟶ m) → B) : C(simplex m, space n B) :=
  (space n B).toSSetObjEquiv (op m) ((sSetTopAdj.unit.app (X n B)).app (op m) x)

private lemma cell_map (f : l ⟶ m) (x : (n ⟶ m) → B) (z : simplex l) :
    cell l (fun a : n ⟶ l => x (a ≫ f)) z = cell m x (z.map f) := by
  have h := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app (X n B)).naturality f.op) x
  exact (congrArg (fun y => (space n B).toSSetObjEquiv (op l) y z) h).trans
    (TopCat.toSSetObjEquiv_naturality_apply f _ z)

private def pathFamily (m : SimplexCategory) (x : (n ⟶ m) → B) :
    C(simplex m × I, space n B) :=
  (cell (up m) (prepend x)).comp ⟨_, conePoint_continuous m⟩

private lemma pathFamily_map (f : l ⟶ m) (x : (n ⟶ m) → B) (z : simplex l) (t : I) :
    pathFamily l (fun a : n ⟶ l => x (a ≫ f)) (z, t) =
      pathFamily m x (z.map f, t) := by
  change cell (up l) _ (conePoint l z t) = cell (up m) _ (conePoint m (z.map f) t)
  rw [conePoint_map, ← cell_map, funext (prepend_map x f)]

private def paths (n : SimplexCategory) (B : CommAlgCat.{u} k) :
    X n B ⟶ TopCat.toSSet.obj (TopCat.of C(I, space n B)) where
  app m := TypeCat.ofHom fun x => (TopCat.toSSetObjEquiv _ m).symm
    (pathFamily m.unop (n := n) (B := B) x).curry
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext z t
    exact pathFamily_map (n := n) (B := B) f.unop x z t

private def apex (n : SimplexCategory) (B : CommAlgCat.{u} k) : space n B :=
  cell ⦋0⦌ (n := n) (B := B) (fun _ => 0) (.single 0)

private lemma pathFamily_zero (x : (n ⟶ m) → B) (z : simplex m) :
    pathFamily m x (z, 0) = apex n B := by
  let f := SimplexCategory.const ⦋0⦌ (up m) 0
  have hz : conePoint m z 0 = (StdSimplex.single (R := ℝ) (0 : Fin 1)).map f := by
    rw [StdSimplex.map_single]
    apply StdSimplex.ext
    simp [conePoint, f]
    rfl
  change cell (up m) _ (conePoint m z 0) = _
  rw [hz, ← cell_map]
  rfl

private lemma pathFamily_one (x : (n ⟶ m) → B) (z : simplex m) :
    pathFamily m x (z, 1) = cell m x z := by
  have hz : conePoint m z 1 = z.map (tailIn m) := by
    apply StdSimplex.ext
    simp [conePoint]
  change cell (up m) _ (conePoint m z 1) = _
  rw [hz, ← cell_map, funext (prepend_tail x)]

private def evalPath (Y : TopCat.{u}) (t : I) : TopCat.of C(I, Y) ⟶ Y :=
  TopCat.ofHom ⟨fun p => p t, continuous_eval_const t⟩

/-- For any commutative `k`-algebra over a commutative ring `k` and any simplex `n`, the
geometric realization of the underlying simplicial set of the algebra coinduced at `n` is
contractible. -/
public theorem contractible_coinduced (n : SimplexCategory) (B : CommAlgCat.{u} k) :
    ContractibleSpace (SSet.toTop.obj ((underlying k).obj (coinduced n B))) := by
  let h := (sSetTopAdj.homEquiv (X n B) _).symm (paths n B)
  have endpoint (t : I) (g : space n B ⟶ space n B)
      (hg : ∀ (m : SimplexCategory) (x : (n ⟶ m) → B) (z : simplex m),
        pathFamily m x (z, t) = g (cell m x z)) :
      h ≫ evalPath (space n B) t = g := by
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [sSetTopAdj.homEquiv_naturality_right, sSetTopAdj.homEquiv_unit _ _ g]
    simp only [h, Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext z
    exact hg m.unop x z
  have h₀ := endpoint 0 (TopCat.const (apex n B)) (fun _ x z => pathFamily_zero x z)
  have h₁ := endpoint 1 (𝟙 _) (fun _ x z => pathFamily_one x z)
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨apex n B, ContinuousMap.Homotopic.symm ⟨?_⟩⟩
  exact {
    toFun := fun z => (h z.2) z.1
    continuous_toFun := continuous_eval.comp
      ((h.hom.continuous.comp continuous_snd).prodMk continuous_fst)
    map_zero_left := fun x => congrArg (fun f => f x) h₀
    map_one_left := fun x => congrArg (fun f => f x) h₁ }

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
