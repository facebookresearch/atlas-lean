/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Resolution

/-!
# Free sums of the regular simplicial module

Fix a shuffle algebra functor and a native cofibrant module identified equivariantly
with the normalization of a simplicial second factor. For a first factor free on any
small constant simplicial set, projection onto finitely many coordinates gives cone
primitives for the comparison in every triple of degrees.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.Opposite Filter
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.DGModelContracts
open HomologicalComplex

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {V : Family R}
    {I : Type u} {A B : ModuleCat.{u} k} {X Y X' Y' : Cochains k}

private def finiteExpansion (p : I → (A ⟶ B)) (s : I → (B ⟶ A)) : Submodule k A where
  carrier := {x | ∀ᶠ t : Finset I in atTop, ∑ i ∈ t, s i (p i x) = x}
  zero_mem' := Eventually.of_forall fun _ => by simp
  add_mem' {x y} hx hy := (hx.and hy).mono fun t h => by
    simp only [map_add, Finset.sum_add_distrib, h.1, h.2]
  smul_mem' a x hx := hx.mono fun t h => by
    simp only [map_smul, ← Finset.smul_sum, h]

private lemma finiteExpansion_all (p : I → (A ⟶ B)) (s : I → (B ⟶ A)) (x : A)
    (h : x ∈ finiteExpansion p s) :
    ∀ᶠ t : Finset I in atTop, ∑ i ∈ t, s i (p i x) = x := h

private theorem sum_exact (f : X ⟶ Y) (g : X' ⟶ Y')
    (p : I → (X ⟶ X')) (s : I → (X' ⟶ X)) (q : I → (Y ⟶ Y')) (r : I → (Y' ⟶ Y))
    (hp : ∀ a, p a ≫ g = f ≫ q a) (hs : ∀ a, s a ≫ f = g ≫ r a)
    (hx : ∀ t x, x ∈ finiteExpansion (fun a => (p a).f t) (fun a => (s a).f t))
    (hy : ∀ t y, y ∈ finiteExpansion (fun a => (q a).f t) (fun a => (r a).f t))
    (i j t : ℤ) (hg : ConeExact g i j t) : ConeExact f i j t := by
  classical
  intro x y hdx hdy
  obtain ⟨T, hTx, hTy⟩ := ((finiteExpansion_all _ _ _ (hx t x)).and
    (finiteExpansion_all _ _ _ (hy j y))).exists
  have lift (a : I) := hg ((p a).f t x) ((q a).f j y)
    (by rw [Hom.comm_apply, hdx, map_zero]) (by
      have e : g.f t ((p a).f t x) = (q a).f t (f.f t x) :=
        ConcreteCategory.congr_hom (congr_hom (hp a) t) x
      rw [e, hdy, Hom.comm_apply])
  choose z w hz hw using lift
  refine ⟨∑ a ∈ T, (s a).f j (z a), ∑ a ∈ T, (r a).f i (w a), ?_, ?_⟩
  · rw [map_sum]
    exact (Finset.sum_congr rfl (fun a _ => by rw [Hom.comm_apply, hz])).trans hTx
  · rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ hTy
    apply Finset.sum_congr rfl
    intro a _
    have e : f.f j ((s a).f j (z a)) = (r a).f j (g.f j (z a)) :=
      ConcreteCategory.congr_hom (congr_hom (hs a) j) (z a)
    rw [e, Hom.comm_apply, ← map_sub, hw]

namespace Family

/-- The simplicial set with constant value `I`. -/
def discrete (I : Type u) : SSet.{u} := (CategoryTheory.Functor.const _).obj I

private def put (R : SAlg k) (i : I) : (regular R).Hom (free R (discrete I)) where
  val :=
    { app := fun n => ModuleCat.ofHom
        ((basis (A := discrete I) (R := R) (n := n) i).restrictScalars k)
      naturality := by
        intro n m f
        ext x
        exact (map_basis (A := discrete I) (R := R) f i x).symm }
  linear n a x := _root_.map_smul (basis (A := discrete I) (R := R) (n := n) i) a x

private def get (R : SAlg k) (i : I) : (free R (discrete I)).Hom (regular R) := by
  classical
  exact extend (A := discrete I) (fun n j => if (show I from j) = i then (1 : R.obj n) else 0)
    (by
      intro n m f j
      change R.map f (if (show I from j) = i then 1 else 0) =
        if (show I from j) = i then 1 else 0
      split <;> simp)

private theorem expansion (n) (x : (free R (discrete I)).val.obj n) :
    x ∈ finiteExpansion (fun i : I => (get R i).val.app n) (fun i => (put R i).val.app n) := by
  classical
  induction x using free_induction with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single j a =>
    change ∀ᶠ t : Finset I in atTop, ∑ i ∈ t, (put R i).val.app n
      ((get R i).val.app n (basis j a)) = basis j a
    filter_upwards [eventually_ge_atTop ({j} : Finset I)] with t ht
    rw [Finset.sum_eq_single_of_mem (show I from j) (ht (by simp))]
    · rw [get, extend_basis]
      change basis (A := discrete I) (R := R) (n := n) j
        (a * (if (show I from j) = j then 1 else 0)) = _
      simp
    · intro i _ hi
      rw [get, extend_basis, ite_eq_right (Ne.symm hi)]
      change basis (A := discrete I) (R := R) (n := n) i (a * 0) = 0
      rw [mul_zero, map_zero]

private theorem tensor_expansion (n) (z : ((free R (discrete I)).tensor V).val.obj n) :
    z ∈ finiteExpansion (fun i : I => ((get R i).tensor V).val.app n)
      (fun i => ((put R i).tensor V).val.app n) := by
  classical
  induction z using tensor_induction with
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul x y =>
    change ∀ᶠ t : Finset I in atTop, ∑ i ∈ t, ((put R i).tensor V).val.app n
      (((get R i).tensor V).val.app n (((free R (discrete I)).tmul V).app n x y)) = _
    filter_upwards [finiteExpansion_all _ _ _ (expansion n x)] with t ht
    simp only [Hom.tensor_tmul]
    exact (map_sum ((((free R (discrete I)).tmul V).app n).flip y) _ t).symm.trans
      (congrArg (fun v => ((free R (discrete I)).tmul V).app n v y) ht)

end Family

private lemma normalized_expansion {U W : Family R} (p : I → U.Hom W) (s : I → W.Hom U)
    (h : ∀ n x, x ∈ finiteExpansion (fun a => (p a).val.app n) (fun a => (s a).val.app n))
    (j : ℤ) (x : (normalizeModule U.val).X j) :
    x ∈ finiteExpansion (fun a => (Moore.map (p a).val).f j)
      (fun a => (Moore.map (s a).val).f j) := by
  classical
  by_cases hj : 0 < j
  · rw [Moore.pos hj x]
    exact Submodule.zero_mem _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
  change ∀ᶠ t : Finset I in atTop, ∑ a ∈ t,
    (Moore.map (s a).val).f _ ((Moore.map (p a).val).f _ x) = x
  filter_upwards [finiteExpansion_all _ _ _ (h _ (Moore.incl U.val n x))] with t ht
  apply Moore.incl_injective U.val n
  simp only [map_sum, Moore.incl_map]
  exact ht

namespace Coefficients

variable {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)

private lemma balanced_expansion {U W : Family R} (p : I → U.Hom W) (s : I → W.Hom U)
    (h : ∀ n x, x ∈ finiteExpansion (fun a => (p a).val.app n) (fun a => (s a).val.app n))
    (j : ℤ) (x : (P.tensor U).X j) :
    x ∈ finiteExpansion (fun a => (P.map (p a)).f j) (fun a => (P.map (s a)).f j) := by
  classical
  let D := finiteExpansion (fun a => (P.map (p a)).f j) (fun a => (P.map (s a)).f j)
  have he : ModuleCat.ofHom D.mkQ = (0 : (P.tensor U).X j ⟶ ModuleCat.of k (_ ⧸ D)) := by
    apply Balanced.hom_ext (U.right N) P.L.map
    intro i l e y z
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    change ∀ᶠ t : Finset I in atTop, ∑ a ∈ t, (P.map (s a)).f j
      ((P.map (p a)).f j (Balanced.pair (U.right N) P.L.map e y z)) =
        Balanced.pair (U.right N) P.L.map e y z
    filter_upwards [finiteExpansion_all _ _ _ (normalized_expansion p s h i y)] with t ht
    simp only [map, Balanced.mapLeft_pair]
    exact (map_sum ((Balanced.pair (U.right N) P.L.map e).flip z) _ t).symm.trans
      (congrArg (fun v => Balanced.pair (U.right N) P.L.map e v z) ht)
  exact (Submodule.Quotient.mk_eq_zero D).mp (ConcreteCategory.congr_hom he x)

open Family

/-- Given a shuffle functor and a cofibrant module identified equivariantly with the normalized
second factor, comparison cone primitives exist for the free simplicial module on a constant
set of generators `I` for any three indices `i,j,t`. -/
theorem discrete_exact (I : Type u) (i j t : ℤ) :
    ConeExact (P.comparison (free R (discrete I))) i j t := by
  have := P.comparison_regular
  exact sum_exact _ (P.comparison (regular R))
    (fun a : I => P.map (get R a)) (fun a => P.map (put R a))
    (fun a => Moore.map ((get R a).tensor V).val)
    (fun a => Moore.map ((put R a).tensor V).val)
    (fun a => (P.comparison_natural _).symm) (fun a => (P.comparison_natural _).symm)
    (P.balanced_expansion _ _ expansion)
    (normalized_expansion _ _ tensor_expansion) i j t (ConeExact.of_isIso _ i j t)

end Coefficients
end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
