/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Free

/-!
# The normalized interval

Over a simplicial commutative algebra, the normalized interval edge has differential
endpoint one minus endpoint zero. With a shuffle algebra functor, pairing with a
normalized vertex gives the normalized endpoint map when the pairing agrees with
that map on constant simplices in every degree. For an interval contraction, pairing
with the edge gives a homotopy from the round trip to the identity.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Interval

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open _root_.AlgebraicTopology.ModuleMooreComplex
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open Family
open scoped Simplicial
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence (tensor_braid tensor_d)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence renaming pair → tensorBilin

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V : Family R}

/-- The free module on the simplicial interval. -/
abbrev line (R : SAlg k) := free R (Δ[1] : SSet.{u})

private theorem map_point {n m : SimplexCategoryᵒᵖ} (v : Fin 2) (f : n ⟶ m) :
    (Δ[1] : SSet.{u}).map f (SSet.stdSimplex.const 1 v n) = SSet.stdSimplex.const 1 v m := by
  rfl

private def normalized (V : Family R) (n : ℕ)
    (x : normalizedSubmodule V.val n) : (normalizeModule V.val).X (-(n : ℤ)) :=
  (Moore.deg V.val n).inv ((termEquiv V.val n).symm x)

private theorem normalized_value (V : Family R) (n : ℕ) (x : normalizedSubmodule V.val n) :
    Moore.incl V.val n (normalized V n x) = x.val := by
  unfold Moore.incl normalized
  change ((Moore.deg V.val n).inv ≫ (Moore.deg V.val n).hom ≫
    (AlgebraicTopology.inclusionOfMooreComplexMap V.val).f n).hom _ = x.val
  rw [Iso.inv_hom_id_assoc]
  exact termEquiv_symm_value V.val n x

/-- A normalized generator at a vertex. -/
@[no_expose] def endpoint (R : SAlg k) (v : Fin 2) : (normalizeModule (line R).val).X 0 :=
  normalized (line R) 0 ⟨basis (SSet.stdSimplex.const 1 v (op ⦋0⦌)) 1, Submodule.mem_top⟩

private def idEdge : (Δ[1] : SSet.{u}).obj (op ⦋1⦌) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private theorem edge_mem (R : SAlg k) :
    basis idEdge 1 - basis (SSet.stdSimplex.const 1 0 (op ⦋1⦌)) 1 ∈
      normalizedSubmodule (line R).val 1 := by
  rw [mem_normalizedSubmodule _ 0]
  intro j
  have hj : j = 0 := by omega
  subst j
  let f := (SimplexCategory.δ (0 : Fin 1).succ).op
  change (line R).val.map f (_ - _) = 0
  rw [map_sub, map_basis, map_basis, map_point]
  have he : (Δ[1] : SSet.{u}).map f idEdge = SSet.stdSimplex.const 1 0 _ := by
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i
    rfl
  rw [he, sub_self]

/-- The identity edge minus the degenerate edge at zero, a normalized element. -/
@[no_expose] def edge (R : SAlg k) : (normalizeModule (line R).val).X (-1) :=
  normalized (line R) 1 ⟨_, edge_mem R⟩

/-- The differential of the normalized edge is endpoint one minus endpoint zero. -/
theorem edge_d (R : SAlg k) :
    (normalizeModule (line R).val).d (-1) 0 (edge R) = endpoint R 1 - endpoint R 0 := by
  apply Moore.incl_injective _ 0
  erw [map_sub, Moore.incl_d 0, edge, normalized_value, endpoint, endpoint,
    normalized_value, normalized_value]
  let f := (SimplexCategory.δ (0 : Fin 2)).op
  change (line R).val.map f (_ - _) = _
  rw [map_sub, map_basis, map_basis, map_point]
  have he : (Δ[1] : SSet.{u}).map f idEdge = SSet.stdSimplex.const 1 1 _ := by
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i
    rfl
  rw [he, show R.map f 1 = 1 from map_one (R.map f).hom]

private def allLeft (n : ℕ) : Shuffle n 0 := ⟨Finset.univ, by simp⟩

private lemma left_id (n : ℕ) : leftProjection (allLeft n) = 𝟙 ⦋n⦌ := by
  ext i : 3
  apply Fin.ext
  change (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card = i.val
  rw [Fin.card_filter_val_lt, min_eq_right (show i.val ≤ n from Nat.le_of_lt_succ i.isLt)]

private lemma sign_zero (n : ℕ) : inversions (allLeft n) = 0 := by
  simp [inversions, allLeft]

private lemma unique (n : ℕ) (s : Shuffle n 0) : s = allLeft n := by
  apply Subtype.ext
  exact s.val.eq_univ_of_card (by simp [s.property])

variable (b : Pairing (line R) U V) (N : ShuffleAlgebraFunctor k)

private lemma endpoint_value (v : Fin 2) (n : ℕ)
    (x : (normalizeModule U.val).X (-(n : ℤ))) :
    Moore.incl V.val n ((b.transpose.shuffle N).f (-(n : ℤ))
      (tensorElement _ _ (add_zero _) x (endpoint R v))) =
      b.app _ (basis (SSet.stdSimplex.const 1 v (op ⦋n⦌)) 1) (Moore.incl U.val n x) := by
  have h := b.transpose.shuffle_apply N n 0 x (endpoint R v)
  rw [Finset.sum_eq_single_of_mem (allLeft n) (Finset.mem_univ _) (fun i _ hi =>
    (hi (unique n i)).elim), sign_zero, pow_zero, one_smul, left_id,
    show (𝟙 ⦋n⦌).op = 𝟙 (op ⦋n⦌) from rfl, U.val.map_id,
    endpoint, normalized_value] at h
  let f := (rightProjection (allLeft n)).op
  have hw : (line R).val.map f (basis (SSet.stdSimplex.const 1 v (op ⦋0⦌)) 1) =
      basis (SSet.stdSimplex.const 1 v (op ⦋n⦌)) 1 := by
    rw [map_basis, map_point, show R.map f 1 = 1 from map_one (R.map f).hom]
    rfl
  exact h.trans (congrArg (fun z => b.app _ z (Moore.incl U.val n x)) hw)

/-- Given a shuffle algebra functor and a simplicial bilinear pairing with the free interval
module on the left, suppose the pairing with the constant simplex at vertex `v` agrees with a
simplicial map `f` in every degree. The shuffle with the normalized vertex on the left then
acts by the normalization of `f`. -/
theorem endpoint_apply (v : Fin 2) (f : U.val ⟶ V.val)
    (h : ∀ n (x : U.val.obj n), b.app n (basis (SSet.stdSimplex.const 1 v n) 1) x = f.app n x)
    (i : ℤ) (x : (normalizeModule U.val).X i) :
    (b.shuffle N).f i (tensorElement _ _ (zero_add i) (endpoint R v) x) =
      (Moore.map f).f i x := by
  by_cases hi : 0 < i
  · simp [Moore.pos hi x, tensorElement]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  apply Moore.incl_injective V.val n
  have he := endpoint_value b N v n x
  rw [Pairing.shuffle_transpose, HomologicalComplex.comp_f, ModuleCat.comp_apply, tensor_braid,
    mul_zero, Int.negOnePow_zero, one_smul, h] at he
  rw [Moore.incl_map]
  exact he

/-- For simplicial module maps `p : U ⟶ V` and `s : V ⟶ U`, a bilinear interval action on `U`
whose endpoints in every degree are first `p` followed by `s`, then the identity. -/
structure Contraction (p : U.Hom V) (s : V.Hom U) where
  act : Pairing (line R) U U
  start : ∀ n (x : U.val.obj n), act.app n (basis (SSet.stdSimplex.const 1 0 n) 1) x =
    s.val.app n (p.val.app n x)
  finish : ∀ n (x : U.val.obj n), act.app n (basis (SSet.stdSimplex.const 1 1 n) 1) x = x

namespace Contraction

variable {p : U.Hom V} {s : V.Hom U} (H : Contraction p s)

/-- Given a shuffle algebra functor and an interval contraction, shuffling the normalized edge
on the left defines a map from degree `j` to degree `i` for `i+1 = j`. -/
def hom {i j : ℤ} (h : i + 1 = j) :
    (normalizeModule U.val).X j →ₗ[k] (normalizeModule U.val).X i :=
  ((H.act.shuffle N).f i).hom.comp
    (tensorBilin _ _ (show -1 + j = i by omega) (edge R))

private theorem map_comp : Moore.map (p.val ≫ s.val) = Moore.map p.val ≫ Moore.map s.val := by
  unfold Moore.map
  rw [CategoryTheory.Functor.map_comp, HomologicalComplex.extendMap_comp]

/-- Given a shuffle algebra functor and an interval contraction from the round trip
through `V` to the identity, the normalized edge homotopy satisfies `dH + Hd = id - s p`
in degree `j` for `i+1 = j`. -/
theorem hom_d {i j : ℤ} (h : i + 1 = j) (x : (normalizeModule U.val).X j) :
    (normalizeModule U.val).d i j (H.hom N h x) +
      H.hom N rfl ((normalizeModule U.val).d j (j + 1) x) =
        x - (Moore.map s.val).f j ((Moore.map p.val).f j x) := by
  subst j
  have he := ConcreteCategory.congr_hom ((H.act.shuffle N).comm i (i + 1))
    (tensorElement _ _ (show -1 + (i + 1) = i by omega) (edge R) x)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, tensor_d _ rfl] at he
  change _ = (H.act.shuffle N).f (i + 1)
    (tensorBilin _ _ (zero_add _) ((normalizeModule (line R).val).d (-1) 0 (edge R)) x +
      (-1 : ℤ).negOnePow • tensorElement _ _ (by omega) (edge R)
        ((normalizeModule U.val).d _ (i + 1 + 1) x)) at he
  rw [edge_d] at he
  erw [map_sub, LinearMap.sub_apply, map_add, map_sub, map_zsmul_unit, Int.negOnePow_neg,
    Int.negOnePow_one, Units.neg_smul, one_smul, endpoint_apply H.act N 1 (𝟙 _) H.finish,
    endpoint_apply H.act N 0 (p.val ≫ s.val) H.start, Moore.map_id, map_comp,
    HomologicalComplex.id_f, ModuleCat.id_apply, HomologicalComplex.comp_f,
    ModuleCat.comp_apply] at he
  rw [← sub_eq_add_neg] at he
  exact eq_sub_iff_add_eq.mp he

end Contraction
end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Interval
