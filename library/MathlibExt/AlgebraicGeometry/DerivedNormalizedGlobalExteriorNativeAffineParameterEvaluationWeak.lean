/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
public import MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
import MathlibExt.Analysis.Convex.StdSimplex
import MathlibExt.Topology.Homotopy.BasepointChange
import MathlibExt.Topology.Homotopy.FiberTransport
import MathlibExt.Topology.Homotopy.FibrationPullback
import MathlibExt.Topology.Homotopy.HomotopyFiberExactness
import MathlibExt.Topology.Homotopy.LoopDegreeShift
import MathlibExt.Topology.Homotopy.MappingPathFibration
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Homotopy.TopCat.Basic

/-!
# Evaluation of a derived stack at its affine parameters

Let `k` be a commutative ring, `Q` a functorial cofibrant replacement of simplicial commutative
`k`-algebras, `X` a derived stack over `k` and `A` a simplicial commutative `k`-algebra. The
affine parameters of `X` at `A` are the simplicial set of maps from the affine functor
`Map(Q A, -)` to `X`. Evaluating a map at the augmentation `Q A ⟶ A` gives a weak equivalence from
the affine parameters to `X(A)`.

Sources recorded with the statement: PTVV arXiv:1111.3209v4, Section 1.1, Proposition 1.14 and
Lemma 1.15 (not read; unverified); HAG II arXiv:math/0404373v7, Sections 1.3.7 and 1.4.1
(not read; unverified). The proof is derived here.
-/

public noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

/-! ### Lifting along Kan fibrations -/

section KanLifting

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

private theorem stdSimplex_ext {n : ℕ} {m : SimplexCategoryᵒᵖ} {x y : (Δ[n] : SSet.{v}).obj m}
    (h : ∀ a, SSet.stdSimplex.asOrderHom x a = SSet.stdSimplex.asOrderHom y a) : x = y :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

/-- A simplex lies in the boundary when it misses a vertex. -/
private theorem mem_boundary {n : ℕ} {m : SimplexCategoryᵒᵖ} {x : (Δ[n] : SSet.{v}).obj m} :
    x ∈ ∂Δ[n].obj m ↔ ∃ j, ∀ a, SSet.stdSimplex.asOrderHom x a ≠ j := by
  change ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x) ↔ _
  simp [Function.Surjective]

/-- A simplex lies in the horn at `i` when it misses a vertex other than `i`. -/
private theorem mem_horn {n : ℕ} {i : Fin (n + 1)} {m : SimplexCategoryᵒᵖ}
    {x : (Δ[n] : SSet.{v}).obj m} :
    x ∈ Λ[n, i].obj m ↔ ∃ j ≠ i, ∀ a, SSet.stdSimplex.asOrderHom x a ≠ j := by
  rw [SSet.mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  simp

private theorem horn_le_boundary (n : ℕ) (i : Fin (n + 1)) :
    Λ[n, i] ≤ (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex) := fun _ _ hx ↦ by
  obtain ⟨j, _, hj⟩ := mem_horn.1 hx
  exact mem_boundary.2 ⟨j, hj⟩

/-- The inclusion of the end `e` of a cylinder: `SSet.ι₀` for `e = 0` and `SSet.ι₁` for `e = 1`. -/
private def cylEnd {X : SSet.{v}} (e : Fin 2) : X ⟶ X ⊗ Δ[1] :=
  lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.{v}.symm e))

private theorem cylEnd_naturality {X Y : SSet.{v}} (e : Fin 2) (f : X ⟶ Y) :
    cylEnd e ≫ f ▷ _ = f ≫ cylEnd e := rfl

private theorem mem_horn_one (e : Fin 2) {m : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{v}).obj m) :
    x ∈ Λ[1, e].obj m ↔
      x = (SSet.const (X := Δ[1]) (SSet.stdSimplex.obj₀Equiv.{v}.symm e)).app m x := by
  rw [mem_horn]
  constructor
  · rintro ⟨j, hj, h⟩
    exact stdSimplex_ext fun a ↦
      (by decide : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c) _ _ _ (h a) hj
  · intro h
    have he := (by decide : ∀ e : Fin 2, 1 - e ≠ e) e
    exact ⟨1 - e, he, fun a ha ↦ he (ha.symm.trans (congrArg (SSet.stdSimplex.asOrderHom · a) h))⟩

/-- Relative homotopy lifting along a Kan fibration: a homotopy in the base lifts, starting from
a given lift of one end and extending a given lift over a subcomplex. -/
private theorem exists_homotopy_lift {S T : SSet.{v}} (p : S ⟶ T) [Fibration p] {X : SSet.{v}}
    (e : Fin 2) (A : X.Subcomplex) (h : X ⊗ Δ[1] ⟶ T) (f : X ⟶ S) (g : (A : SSet) ⊗ Δ[1] ⟶ S)
    (hf : f ≫ p = cylEnd e ≫ h) (hg : g ≫ p = A.ι ▷ _ ≫ h) (hfg : cylEnd e ≫ g = A.ι ≫ f) :
    ∃ k : X ⊗ Δ[1] ⟶ S, k ≫ p = h ∧ cylEnd e ≫ k = f ∧ A.ι ▷ _ ≫ k = g := by
  have key {Y : SSet.{v}} : fst Y (Λ[1, e] : SSet) ≫ cylEnd e = Y ◁ (Λ[1, e]).ι := by
    ext n ⟨y, x, hx⟩
    · rfl
    · exact ((mem_horn_one e x).1 hx).symm
  have po := SSet.Subcomplex.unionProd.isPushout A Λ[1, e]
  let d := po.desc (fst _ _ ≫ f) g (by
    rw [← key, Category.assoc, hfg, whiskerRight_fst_assoc])
  have hd₁ : SSet.Subcomplex.unionProd.ι₁ A Λ[1, e] ≫ d = fst _ _ ≫ f := po.inl_desc _ _ _
  have hd₂ : SSet.Subcomplex.unionProd.ι₂ A Λ[1, e] ≫ d = g := po.inr_desc _ _ _
  have : HasLiftingProperty (A.unionProd Λ[1, e]).ι p :=
    SSet.anodyneExtensions_unionProd_ι _ _ (SSet.anodyneExtensions.horn_ι e) _
      ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
  have sq : CommSq d (A.unionProd Λ[1, e]).ι p h := ⟨by
    apply po.hom_ext
    · rw [reassoc_of% hd₁, hf, reassoc_of% key]; rfl
    · rw [reassoc_of% hd₂, hg]; rfl⟩
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · have hx : cylEnd e = lift (𝟙 X) (SSet.Subcomplex.lift (SSet.const
        (SSet.stdSimplex.obj₀Equiv.{v}.symm e)) (by
          rintro n _ ⟨x, rfl⟩
          exact (mem_horn_one e _).2 rfl)) ≫ SSet.Subcomplex.unionProd.ι₁ A Λ[1, e] ≫
          (A.unionProd Λ[1, e]).ι := rfl
    rw [hx, Category.assoc, Category.assoc, sq.fac_left, hd₁, lift_fst_assoc, Category.id_comp]
  · exact (congrArg (SSet.Subcomplex.unionProd.ι₂ A Λ[1, e] ≫ ·) sq.fac_left).trans hd₂

/-- The contraction of a simplex to its first vertex. -/
private def coneMap (n : ℕ) : (Δ[n] : SSet.{v}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun x ↦ SSet.stdSimplex.objMk
    ⟨fun a ↦ if SSet.stdSimplex.asOrderHom x.2 a = 0 then 0 else SSet.stdSimplex.asOrderHom x.1 a,
      fun a b hab ↦ by
        have h := (SSet.stdSimplex.asOrderHom x.2).monotone hab
        dsimp only
        split_ifs with h₁ h₂
        · rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (h.trans_eq ‹_›) (Fin.zero_le _)) h₁
        · exact (SSet.stdSimplex.asOrderHom x.1).monotone hab⟩
  naturality _ _ _ := rfl

private theorem cylEnd_zero_coneMap (n : ℕ) : cylEnd 0 ≫ coneMap.{v} n =
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  ext m x
  exact stdSimplex_ext fun _ ↦ rfl

private theorem cylEnd_one_coneMap (n : ℕ) : cylEnd 1 ≫ coneMap.{v} n = 𝟙 _ := by
  ext m x
  exact stdSimplex_ext fun _ ↦ rfl

private theorem coneMap_mem_horn {n : ℕ} {m : SimplexCategoryᵒᵖ} {x : (Δ[n] : SSet.{v}).obj m}
    (hx : x ∈ Λ[n, 0].obj m) (t : (Δ[1] : SSet.{v}).obj m) :
    (coneMap n).app m (x, t) ∈ Λ[n, 0].obj m := by
  obtain ⟨j, hj, h⟩ := mem_horn.1 hx
  refine mem_horn.2 ⟨j, hj, fun a ↦ ?_⟩
  change (if SSet.stdSimplex.asOrderHom t a = 0 then 0 else SSet.stdSimplex.asOrderHom x a) ≠ j
  split_ifs
  · exact hj.symm
  · exact h a

/-- A Kan fibration lifts against all boundary inclusions when it is onto on vertices and every
simplex of a fibre with constant boundary bounds. -/
private theorem rlp_boundary_of_fillers {S T : SSet.{v}} (p : S ⟶ T) [Fibration p]
    (h0 : ∀ t : (Δ[0] : SSet.{v}) ⟶ T, ∃ s : Δ[0] ⟶ S, s ≫ p = t)
    (h1 : ∀ (s : S _⦋0⦌) (n : ℕ) (a : (Δ[n] : SSet.{v}) ⟶ S),
      a ≫ p = SSet.const (p.app _ s) → ∂Δ[n].ι ≫ a = SSet.const s →
      ∃ w : (Δ[n + 1] : SSet.{v}) ⟶ S, SSet.stdSimplex.δ 0 ≫ w = a ∧
        (∀ j : Fin (n + 1), SSet.stdSimplex.δ j.succ ≫ w = SSet.const s) ∧
        w ≫ p = SSet.const (p.app _ s)) :
    SSet.modelCategoryQuillen.I.rlp p := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u b} sq ↦ ?_⟩
  obtain _ | n := n
  · obtain ⟨s, hs⟩ := h0 b
    exact CommSq.HasLift.mk' ⟨s, SSet.boundary.hom_ext₀, hs⟩
  let i : (∂Δ[n + 1] : SSet.{v}) ⟶ Δ[n + 1] := ∂Δ[n + 1].ι
  -- the horn at the first vertex, as a subcomplex of the boundary, and its contraction
  let A := (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{v}).Subcomplex).preimage i
  let c := coneMap.{v} (n + 1)
  let d : (A : SSet) ⊗ Δ[1] ⟶ (∂Δ[n + 1] : SSet) :=
    SSet.Subcomplex.lift (A.ι ▷ _ ≫ i ▷ _ ≫ c) (by
      rintro m _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩
      exact horn_le_boundary _ _ _ (coneMap_mem_horn hx t))
  have hd : d ≫ i = A.ι ▷ _ ≫ i ▷ _ ≫ c := rfl
  let v₀ : (∂Δ[n + 1] : SSet.{v}) _⦋0⦌ := ⟨SSet.stdSimplex.obj₀Equiv.symm 0,
    mem_boundary.2 ⟨1, fun _ ↦ Fin.zero_ne_one⟩⟩
  let s := u.app _ v₀
  have hs : p.app _ s = b.app _ (i.app _ v₀) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) v₀
  have hd₀ : cylEnd 0 ≫ d = SSet.const v₀ := by
    rw [← cancel_mono i, Category.assoc, hd, ← Category.assoc, cylEnd_naturality, Category.assoc,
      ← Category.assoc (cylEnd 0), cylEnd_naturality, Category.assoc, cylEnd_zero_coneMap]
    rfl
  have hd₁ : cylEnd 1 ≫ d = A.ι := by
    rw [← cancel_mono i, Category.assoc, hd, ← Category.assoc, cylEnd_naturality, Category.assoc,
      ← Category.assoc (cylEnd 1), cylEnd_naturality, Category.assoc, cylEnd_one_coneMap,
      Category.comp_id]
  have hc : cylEnd 0 ≫ c ≫ b = SSet.const (p.app _ s) := by
    rw [← Category.assoc, cylEnd_zero_coneMap, SSet.const_comp, hs]; rfl
  -- deform the given map on the boundary into a fibre
  obtain ⟨g, hg, hg₁, hgA⟩ := exists_homotopy_lift p 1 A (i ▷ _ ≫ c ≫ b) u (d ≫ u)
    (by rw [sq.w, ← Category.assoc, cylEnd_naturality, Category.assoc, ← Category.assoc (cylEnd 1),
      cylEnd_one_coneMap, Category.id_comp])
    (by rw [Category.assoc, sq.w, ← Category.assoc, hd]; simp only [Category.assoc])
    (by rw [← Category.assoc, hd₁])
  have hgA₀ : A.ι ≫ cylEnd 0 ≫ g = SSet.const s := by
    rw [← Category.assoc, ← cylEnd_naturality, Category.assoc, hgA, ← Category.assoc, hd₀,
      SSet.const_comp]
  have face (j : Fin (n + 1)) : SSet.boundary.ι j.succ ≫ cylEnd 0 ≫ g = SSet.const s := by
    have h : SSet.boundary.ι j.succ = SSet.Subcomplex.lift (SSet.boundary.ι j.succ) (by
        rintro m _ ⟨x, rfl⟩
        exact mem_horn.2 ⟨j.succ, Fin.succ_ne_zero j, fun a ↦ Fin.succAbove_ne j.succ _⟩) ≫ A.ι :=
      rfl
    rw [h, Category.assoc, hgA₀, SSet.comp_const]
  obtain ⟨w, hw₀, hw, hwp⟩ := h1 s n (SSet.boundary.ι 0 ≫ cylEnd 0 ≫ g)
    (by rw [Category.assoc, Category.assoc, hg, ← Category.assoc (cylEnd 0), cylEnd_naturality,
      Category.assoc, hc, SSet.comp_const, SSet.comp_const])
    (by
      have h : ∂Δ[n].ι ≫ SSet.boundary.ι 0 =
          SSet.Subcomplex.lift (∂Δ[n].ι ≫ SSet.boundary.ι 0) (by
            rintro m _ ⟨⟨x, hx⟩, rfl⟩
            obtain ⟨j, hj⟩ := mem_boundary.1 hx
            exact mem_horn.2 ⟨j.succ, Fin.succ_ne_zero j, fun a ha ↦
              hj a (Fin.succ_injective _ ha)⟩) ≫ A.ι := rfl
      rw [← Category.assoc, h, Category.assoc, hgA₀, SSet.comp_const])
  obtain ⟨k, hk, -, hk'⟩ := exists_homotopy_lift p 0 ∂Δ[n + 1] (c ≫ b) w g (by rw [hwp, hc]) hg (by
    apply SSet.boundary.hom_ext
    intro j
    rw [SSet.boundary.ι_ι_assoc]
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · exact hw₀.symm
    · rw [hw, face])
  refine CommSq.HasLift.mk' ⟨cylEnd 1 ≫ k, ?_, ?_⟩
  · rw [← Category.assoc, ← cylEnd_naturality, Category.assoc, hk', hg₁]
  · rw [Category.assoc, hk, ← Category.assoc, cylEnd_one_coneMap, Category.id_comp]

end KanLifting

/-! ### Singular complexes of fibrations -/

section Singular

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra Convexity Set
open scoped Simplicial SSet.modelCategoryQuillen

section Simplex

variable {m n : ℕ}

/-- The point of a simplex with given barycentric coordinates. -/
private def simplexMk (w : Fin m → ℝ) (h : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) :
    StdSimplex ℝ (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using h.1 i
  total := by simpa [Finsupp.sum_fintype] using h.2

private theorem simplex_ext {x y : StdSimplex ℝ (Fin m)} (h : ∀ i, x.weights i = y.weights i) :
    x = y := StdSimplex.ext (Finsupp.ext h)

private theorem continuous_simplexMk {X : Type*} [TopologicalSpace X] {w : X → Fin m → ℝ}
    (h : ∀ x, (∀ i, 0 ≤ w x i) ∧ ∑ i, w x i = 1) (hw : Continuous w) :
    Continuous fun x ↦ simplexMk (w x) (h x) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous_iff.2 hw

private theorem map_weights_apply {f : Fin m → Fin n} (hf : Function.Injective f)
    (x : StdSimplex ℝ (Fin m)) (i : Fin m) : (StdSimplex.map f x).weights (f i) = x.weights i :=
  Finsupp.mapDomain_apply_of_injective hf _ _

private theorem map_succAbove_weights_self (j : Fin (n + 1)) (x : StdSimplex ℝ (Fin n)) :
    (StdSimplex.map j.succAbove x).weights j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; exact Fin.succAbove_ne j i hi)

/-- The smallest barycentric coordinate other than the one at `i`. -/
private def sideMin (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) : ℝ :=
  (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty fun j ↦ x.weights (i.succAbove j)

private theorem sideMin_le (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) (j : Fin (n + 2))
    (hj : j ≠ i) : sideMin i x ≤ x.weights j := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  exact Finset.inf'_le _ (Finset.mem_univ k)

private theorem exists_sideMin (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) :
    ∃ j, j ≠ i ∧ x.weights j = sideMin i x := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (n + 1)))
    fun j ↦ x.weights (i.succAbove j)
  exact ⟨i.succAbove k, Fin.succAbove_ne i k, hk.symm⟩

private theorem sideMin_nonneg (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) :
    0 ≤ sideMin i x := by
  obtain ⟨j, _, hj⟩ := exists_sideMin i x
  exact hj ▸ x.weights_nonneg j

private theorem sideMin_le_one (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) :
    sideMin i x ≤ 1 := by
  obtain ⟨j, _, hj⟩ := exists_sideMin i x
  exact hj ▸ x.weights_apply_le_one j

private theorem continuous_sideMin (i : Fin (n + 2)) : Continuous (sideMin i) :=
  Continuous.finset_inf'_apply _ fun _ _ ↦ StdSimplex.continuous_weights_apply (R := ℝ) _

/-- Lower all coordinates but the one at `i` by the amount by which their minimum exceeds `t`,
and raise the one at `i` to compensate. -/
private def slideCoord (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) (t : unitInterval)
    (j : Fin (n + 2)) : ℝ :=
  if j = i then x.weights j + (n + 1) * max (sideMin i x - t) 0
  else x.weights j - max (sideMin i x - t) 0

private theorem slideCoord_mem (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2)))
    (t : unitInterval) : (∀ j, 0 ≤ slideCoord i x t j) ∧ ∑ j, slideCoord i x t j = 1 := by
  have h0 : max (sideMin i x - t) 0 ≤ sideMin i x :=
    max_le (sub_le_self _ t.2.1) (sideMin_nonneg i x)
  refine ⟨fun j ↦ ?_, ?_⟩
  · unfold slideCoord
    split_ifs with h
    · have := x.weights_nonneg j
      have : (0 : ℝ) ≤ max (sideMin i x - t) 0 := le_max_right _ _
      positivity
    · exact sub_nonneg.2 (h0.trans (sideMin_le i x j h))
  · rw [Fin.sum_univ_succAbove _ i]
    have h1 := x.total_of_fintype
    rw [Fin.sum_univ_succAbove _ i] at h1
    simp only [slideCoord, ite_true, Fin.succAbove_ne, ite_false, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith

/-- The point with coordinates `slideCoord i x t`. For `t = 0` it lies on a face other than the one
opposite to `i`, and it is `x` when `t` is at least the smallest of the other coordinates. -/
private def slide (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) (t : unitInterval) :
    StdSimplex ℝ (Fin (n + 2)) := simplexMk (slideCoord i x t) (slideCoord_mem i x t)

private theorem continuous_slide (i : Fin (n + 2)) :
    Continuous fun z : StdSimplex ℝ (Fin (n + 2)) × unitInterval ↦ slide i z.1 z.2 := by
  apply continuous_simplexMk
  apply continuous_pi
  intro j
  have h1 : Continuous fun z : StdSimplex ℝ (Fin (n + 2)) × unitInterval ↦ z.1.weights j :=
    (StdSimplex.continuous_weights_apply (R := ℝ) j).comp continuous_fst
  have h2 : Continuous fun z : StdSimplex ℝ (Fin (n + 2)) × unitInterval ↦
      max (sideMin i z.1 - z.2) 0 :=
    (((continuous_sideMin i).comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).max continuous_const
  unfold slideCoord
  split_ifs
  · exact h1.add (continuous_const.mul h2)
  · exact h1.sub h2

private theorem slide_of_le (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2))) (t : unitInterval)
    (h : sideMin i x ≤ t) : slide i x t = x := by
  apply simplex_ext
  intro j
  change slideCoord i x t j = _
  unfold slideCoord
  rw [max_eq_right (sub_nonpos.2 h)]
  split_ifs <;> simp

private theorem slide_zero_weights (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 2)))
    (j : Fin (n + 2)) (hj : j ≠ i) (h : x.weights j = sideMin i x) :
    (slide i x 0).weights j = 0 := by
  change slideCoord i x 0 j = _
  unfold slideCoord
  rw [ite_eq_right hj, h]
  simp [sideMin_nonneg]

end Simplex

/-- The homotopy lifting property in terms of continuous maps, for a parameter space in any
smaller universe. -/
private theorem exists_continuousMap_lift {E B : TopCat.{v}} (p : E ⟶ B)
    (hp : ∀ W : TopCat.{v}, HasLiftingProperty (TopCat.ι₀ (X := W)) p) {W : Type}
    [TopologicalSpace W] (a : C(W, E)) (H : C(W × unitInterval, B)) (h : ∀ w, p (a w) = H (w, 0)) :
    ∃ L : C(W × unitInterval, E), (∀ w, L (w, 0) = a w) ∧ ∀ z, p (L z) = H z := by
  have := hp (TopCat.of (ULift.{v} W))
  let u : TopCat.of (ULift.{v} W) ⟶ E := TopCat.ofHom (a.comp ⟨ULift.down, continuous_uliftDown⟩)
  let b : TopCat.of (ULift.{v} W) ⊗ TopCat.I ⟶ B := TopCat.ofHom (H.comp
    ⟨fun z ↦ (z.1.down, TopCat.I.homeomorph z.2), by
      exact (continuous_uliftDown.comp continuous_fst).prodMk
        (TopCat.I.homeomorph.continuous.comp continuous_snd)⟩)
  have sq : CommSq u TopCat.ι₀ p b := ⟨TopCat.hom_ext (ContinuousMap.ext fun w ↦ by
    change p (a w.down) = H (w.down, TopCat.I.homeomorph.{v} 0)
    rw [h, TopCat.I.homeomorph_zero])⟩
  let k : C(W × unitInterval, (TopCat.of (ULift.{v} W) ⊗ TopCat.I : TopCat)) :=
    ⟨fun z ↦ (ULift.up z.1, TopCat.I.homeomorph.symm z.2), by
      exact (continuous_uliftUp.comp continuous_fst).prodMk
        (TopCat.I.homeomorph.symm.continuous.comp continuous_snd)⟩
  refine ⟨sq.lift.hom.comp k, fun w ↦ ?_, fun z ↦ ?_⟩
  · exact ConcreteCategory.congr_hom sq.fac_left (ULift.up w)
  · refine (ConcreteCategory.congr_hom sq.fac_right (k z)).trans ?_
    change H (z.1, TopCat.I.homeomorph.{v} (TopCat.I.homeomorph.symm z.2)) = H z
    rw [Homeomorph.apply_symm_apply]

/-- Filling a horn of singular simplices along a map with the homotopy lifting property. -/
private theorem exists_horn_lift {n : ℕ} (i : Fin (n + 2)) {E B : TopCat.{v}} (p : E ⟶ B)
    (hp : ∀ W : TopCat.{v}, HasLiftingProperty (TopCat.ι₀ (X := W)) p)
    (f : ∀ j : Fin (n + 2), j ≠ i → C(StdSimplex ℝ (Fin (n + 1)), E))
    (hf : ∀ j hj k hk y z, StdSimplex.map j.succAbove y = StdSimplex.map k.succAbove z →
      f j hj y = f k hk z)
    (b : C(StdSimplex ℝ (Fin (n + 2)), B))
    (hb : ∀ j hj y, p (f j hj y) = b (StdSimplex.map j.succAbove y)) :
    ∃ g : C(StdSimplex ℝ (Fin (n + 2)), E),
      (∀ j hj y, g (StdSimplex.map j.succAbove y) = f j hj y) ∧ ∀ x, p (g x) = b x := by
  have face (x : StdSimplex ℝ (Fin (n + 2))) (j : Fin (n + 2)) (hj : j ≠ i)
      (hx : x.weights j = sideMin i x) : ∃ y, StdSimplex.map j.succAbove y = slide i x 0 :=
    StdSimplex.face_factor_succAbove _ j (slide_zero_weights i x j hj hx)
  -- the prescribed map on the retraction to the horn
  obtain ⟨a, ha⟩ : ∃ a : StdSimplex ℝ (Fin (n + 2)) → E, ∀ x j (hj : j ≠ i) y,
      StdSimplex.map j.succAbove y = slide i x 0 → a x = f j hj y := by
    have h (x : StdSimplex ℝ (Fin (n + 2))) : ∃ e, ∀ j (hj : j ≠ i) y,
        StdSimplex.map j.succAbove y = slide i x 0 → e = f j hj y := by
      obtain ⟨j, hj, hx⟩ := exists_sideMin i x
      obtain ⟨y, hy⟩ := face x j hj hx
      exact ⟨f j hj y, fun k hk z hz ↦ hf _ _ _ _ _ _ (hy.trans hz.symm)⟩
    choose a ha using h
    exact ⟨a, ha⟩
  have hac : Continuous a := by
    let C (j : {j : Fin (n + 2) // j ≠ i}) : Set (StdSimplex ℝ (Fin (n + 2))) :=
      {x | x.weights j = sideMin i x}
    refine (locallyFinite_of_finite C).continuous ?_ ?_ fun j ↦ ?_
    · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
      obtain ⟨j, hj, hx⟩ := exists_sideMin i x
      exact ⟨⟨j, hj⟩, hx⟩
    · exact fun j ↦ isClosed_eq (StdSimplex.continuous_weights_apply (R := ℝ) j.1)
        (continuous_sideMin i)
    · rw [continuousOn_iff_continuous_domRestrict]
      choose g hg using fun x : C j ↦ face x.1 j.1 j.2 x.2
      have hgc : Continuous g :=
        (StdSimplex.isClosedEmbedding_map_succAbove j.1).isEmbedding.continuous_iff.2
          (((continuous_slide i).comp (continuous_subtype_val.prodMk continuous_const)).congr
            fun x ↦ (hg x).symm)
      exact ((f j.1 j.2).continuous.comp hgc).congr fun x ↦ (ha x.1 j.1 j.2 _ (hg x)).symm
  obtain ⟨L, hL₀, hL⟩ := exists_continuousMap_lift p hp ⟨a, hac⟩
    (b.comp ⟨fun z ↦ slide i z.1 z.2, continuous_slide i⟩) (by
      intro x
      obtain ⟨j, hj, hx⟩ := exists_sideMin i x
      obtain ⟨y, hy⟩ := face x j hj hx
      change p (a x) = b (slide i x 0)
      rw [ha x j hj _ hy, hb, hy])
  let s : C(StdSimplex ℝ (Fin (n + 2)), unitInterval) :=
    ⟨fun x ↦ ⟨sideMin i x, sideMin_nonneg i x, sideMin_le_one i x⟩,
      (continuous_sideMin i).subtype_mk _⟩
  refine ⟨L.comp ((ContinuousMap.id _).prodMk s), fun j hj y ↦ ?_, fun x ↦ ?_⟩
  · let x := StdSimplex.map j.succAbove y
    have h0 : s x = 0 := Subtype.ext (le_antisymm
      ((sideMin_le i x j hj).trans_eq (map_succAbove_weights_self j y)) (sideMin_nonneg i x))
    change L (x, s x) = _
    rw [h0, hL₀]
    refine ha x j hj y ?_
    exact (slide_of_le i x 0 (congrArg Subtype.val h0).le).symm
  · change p (L (x, s x)) = _
    rw [hL]
    exact congrArg b (slide_of_le i x (s x) le_rfl)

/-- Maps from a simplex to a singular complex, as continuous maps on the topological simplex. -/
private def simplexMap {X : TopCat.{v}} {n : ℕ} :
    ((Δ[n] : SSet.{v}) ⟶ TopCat.toSSet.obj X) ≃ C(StdSimplex ℝ (Fin (n + 1)), X) :=
  SSet.yonedaEquiv.trans (X.toSSetObjEquiv (op ⦋n⦌))

/-- Simplicial operators act on `simplexMap` by the affine maps of simplices. -/
private theorem simplexMap_precomp {X : TopCat.{v}} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (a : (Δ[n] : SSet.{v}) ⟶ TopCat.toSSet.obj X) (x : StdSimplex ℝ (Fin (m + 1))) :
    simplexMap (SSet.stdSimplex.map f ≫ a) x = simplexMap a (StdSimplex.map f x) := by
  have h : SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ a) =
      (TopCat.toSSet.obj X).map f.op (SSet.yonedaEquiv a) :=
    ConcreteCategory.congr_hom (a.naturality f.op) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  change X.toSSetObjEquiv (op ⦋m⦌) (SSet.yonedaEquiv _) x = _
  rw [h]
  rfl

private theorem simplexMap_postcomp {X Y : TopCat.{v}} {n : ℕ} (f : X ⟶ Y)
    (a : (Δ[n] : SSet.{v}) ⟶ TopCat.toSSet.obj X) (x : StdSimplex ℝ (Fin (n + 1))) :
    simplexMap (a ≫ TopCat.toSSet.map f) x = f (simplexMap a x) := rfl

/-- The singular complex of a map with the homotopy lifting property is a Kan fibration. -/
private theorem fibration_toSSet_map {E B : TopCat.{v}} (p : E ⟶ B)
    (hp : ∀ W : TopCat.{v}, HasLiftingProperty (TopCat.ι₀ (X := W)) p) :
    Fibration (TopCat.toSSet.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  constructor
  intro u b sq
  let f (j : Fin (n + 2)) (hj : j ≠ i) := simplexMap (SSet.horn.ι i j hj ≫ u)
  have hf₁ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k)
      (y z : StdSimplex ℝ (Fin (n + 1)))
      (hyz : StdSimplex.map j.succAbove y = StdSimplex.map k.succAbove z) :
      f j hj y = f k hk z := by
    obtain _ | n := n
    · omega
    have hc := (SSet.horn.isCompatible_iff _).1 (SSet.horn.IsCompatible.of_hom u) j k hj hk hjk
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    rw [Fin.pred_succ, Fin.castPred_castSucc] at hc
    have hjk' : j ≤ k := Fin.le_castSucc_iff.2 hjk
    have hy : y.weights k = 0 := by
      have h := map_weights_apply (Fin.succAbove_right_injective (p := j.castSucc)) y k
      rw [Fin.succAbove_castSucc_of_le _ _ hjk'] at h
      rw [← h, hyz, map_succAbove_weights_self]
    have hz : z.weights j = 0 := by
      have h := map_weights_apply (Fin.succAbove_right_injective (p := k.succ)) z j
      rw [Fin.succAbove_succ_of_le _ _ hjk'] at h
      rw [← h, ← hyz, map_succAbove_weights_self]
    obtain ⟨y, rfl⟩ := StdSimplex.face_factor_succAbove y k hy
    obtain ⟨z, rfl⟩ := StdSimplex.face_factor_succAbove z j hz
    obtain rfl : y = z := by
      refine StdSimplex.map_injective (f := j.castSucc.succAbove ∘ k.succAbove)
        (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective) ?_
      have h : j.castSucc.succAbove ∘ k.succAbove = k.succ.succAbove ∘ j.succAbove :=
        congrArg (fun g : ⦋n⦌ ⟶ ⦋n + 2⦌ ↦ (g.toOrderHom : Fin (n + 1) → Fin (n + 3)))
          (SimplexCategory.δ_comp_δ hjk').symm
      exact (StdSimplex.map_map y k.succAbove j.castSucc.succAbove).symm.trans (hyz.trans
        ((StdSimplex.map_map z j.succAbove k.succ.succAbove).trans
          (congrArg (StdSimplex.map · z) h.symm)))
    have h := congrArg (fun a ↦ simplexMap a y) hc
    exact (simplexMap_precomp (SimplexCategory.δ k) (SSet.horn.ι i _ hj ≫ u) y).symm.trans
      (h.trans (simplexMap_precomp (SimplexCategory.δ j) (SSet.horn.ι i _ hk ≫ u) y))
  obtain ⟨g, hg, hg'⟩ := exists_horn_lift i p hp f (fun j hj k hk y z h ↦ by
      obtain hjk | rfl | hjk := lt_trichotomy j k
      · exact hf₁ j k hj hk hjk y z h
      · rw [StdSimplex.map_injective Fin.succAbove_right_injective h]
      · exact (hf₁ k j hk hj hjk z y h.symm).symm) (simplexMap b) (fun j hj y ↦ by
    have h1 : (SSet.horn.ι i j hj ≫ u) ≫ TopCat.toSSet.map p = SSet.stdSimplex.δ j ≫ b := by
      rw [Category.assoc, sq.w, SSet.horn.ι_ι_assoc]
    rw [← simplexMap_postcomp, h1]
    exact simplexMap_precomp _ _ _)
  refine CommSq.HasLift.mk' ⟨simplexMap.symm g, ?_, ?_⟩
  · apply SSet.horn.hom_ext'
    intro j hj
    apply simplexMap.injective
    ext y
    rw [SSet.horn.ι_ι_assoc]
    refine (simplexMap_precomp _ _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact hg j hj y
  · apply simplexMap.injective
    ext x
    rw [simplexMap_postcomp]
    rw [Equiv.apply_symm_apply]
    exact hg' x

end Singular

/-! ### Simplices as quotients of cubes -/

section CubeSimplex

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra Convexity Set
open scoped SSet.modelCategoryQuillen Topology.Homotopy unitInterval

/-- The point at height `t` on the segment from a point of the first face of a simplex to its
first vertex. -/
private def conePoint {n : ℕ} (t : I) (y : StdSimplex ℝ (Fin (n + 1))) :
    StdSimplex ℝ (Fin (n + 2)) :=
  simplexMk (Fin.cons (t : ℝ) fun i ↦ (1 - t) * y.weights i) ⟨fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact t.2.1
    · exact mul_nonneg (sub_nonneg.2 t.2.2) (y.weights_nonneg j), by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, y.total_of_fintype]
    ring⟩

private theorem conePoint_succ {n : ℕ} (t : I) (y : StdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (conePoint t y).weights i.succ = (1 - t) * y.weights i := rfl

/-- The parametrisation of a simplex by a cube, as an iterated cone. -/
private def cubeSimplex : (n : ℕ) → (Fin n → I) → StdSimplex ℝ (Fin (n + 1))
  | 0, _ => StdSimplex.single 0
  | _ + 1, u => conePoint (u 0) (cubeSimplex _ (Fin.tail u))

private theorem continuous_cubeSimplex : (n : ℕ) → Continuous (cubeSimplex n)
  | 0 => continuous_const
  | n + 1 => by
    have ih := continuous_cubeSimplex n
    change Continuous fun u : Fin (n + 1) → I ↦ conePoint (u 0) (cubeSimplex n (Fin.tail u))
    unfold conePoint
    apply continuous_simplexMk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact continuous_subtype_val.comp (continuous_apply 0)
    · exact (continuous_const.sub (continuous_subtype_val.comp (continuous_apply 0))).mul
        ((StdSimplex.continuous_weights_apply (R := ℝ) j).comp (ih.comp
          (continuous_pi fun i ↦ continuous_apply i.succ)))

/-- The parametrisation sends exactly the boundary of the cube to the boundary of the simplex. -/
private theorem cubeSimplex_boundary_iff : (n : ℕ) → (u : Fin n → I) →
    ((∃ j, (cubeSimplex n u).weights j = 0) ↔ u ∈ Cube.boundary (Fin n))
  | 0, u => by
    constructor
    · rintro ⟨j, hj⟩
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      simp [cubeSimplex, StdSimplex.single] at hj
    · rintro ⟨i, _⟩
      exact i.elim0
  | n + 1, u => by
    have ih := cubeSimplex_boundary_iff n (Fin.tail u)
    constructor
    · rintro ⟨j, hj⟩
      revert hj
      refine Fin.cases (fun hj ↦ ?_) (fun j hj ↦ ?_) j
      · exact ⟨0, Or.inl (Subtype.ext hj)⟩
      · obtain h | h := mul_eq_zero.1 ((conePoint_succ _ _ j).symm.trans hj)
        · exact ⟨0, Or.inr (Subtype.ext (sub_eq_zero.1 h).symm)⟩
        · obtain ⟨i, hi⟩ := ih.1 ⟨j, h⟩
          exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.cases (fun hi ↦ ?_) (fun i hi ↦ ?_) i
      · obtain h | h := hi
        · exact ⟨0, congrArg Subtype.val h⟩
        · refine ⟨1, ?_⟩
          change (conePoint (u 0) _).weights (Fin.succ 0) = 0
          rw [conePoint_succ, h]
          simp
      · obtain ⟨j, hj⟩ := ih.2 ⟨i, hi⟩
        refine ⟨j.succ, ?_⟩
        change (conePoint (u 0) _).weights j.succ = 0
        rw [conePoint_succ, hj, mul_zero]

private theorem cubeSimplex_succ_eq {n : ℕ} {u w : Fin (n + 1) → I}
    (h : cubeSimplex (n + 1) u = cubeSimplex (n + 1) w) : u 0 = w 0 ∧
      (u 0 = 1 ∨ cubeSimplex n (Fin.tail u) = cubeSimplex n (Fin.tail w)) := by
  have h₀ : u 0 = w 0 := Subtype.ext (congrArg (fun x ↦ x.weights 0) h)
  refine ⟨h₀, or_iff_not_imp_left.2 fun h₁ ↦ simplex_ext fun i ↦ ?_⟩
  have h₂ := congrArg (fun x ↦ x.weights i.succ) h
  change (1 - (u 0 : ℝ)) * _ = (1 - (w 0 : ℝ)) * _ at h₂
  rw [← h₀] at h₂
  exact mul_left_cancel₀ (sub_ne_zero.2 fun h₃ ↦ h₁ (Subtype.ext h₃.symm)) h₂

/-- Points of the cube with the same image are equal or both on the boundary. -/
private theorem cubeSimplex_eq : (n : ℕ) → (u w : Fin n → I) → cubeSimplex n u = cubeSimplex n w →
    u = w ∨ u ∈ Cube.boundary (Fin n) ∧ w ∈ Cube.boundary (Fin n)
  | 0, u, w, _ => Or.inl (Subsingleton.elim _ _)
  | n + 1, u, w, h => by
    obtain ⟨h₀, h₁ | h₁⟩ := cubeSimplex_succ_eq h
    · exact Or.inr ⟨⟨0, Or.inr h₁⟩, ⟨0, Or.inr (h₀ ▸ h₁)⟩⟩
    · obtain h₂ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := cubeSimplex_eq n _ _ h₁
      · exact Or.inl (by rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail w, h₀, h₂])
      · exact Or.inr ⟨⟨i.succ, hi⟩, ⟨j.succ, hj⟩⟩

private theorem cubeSimplex_surjective : (n : ℕ) → Function.Surjective (cubeSimplex n)
  | 0 => fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  | n + 1 => fun y ↦ by
    let t : I := ⟨y.weights 0, y.weights_nonneg 0, y.weights_apply_le_one 0⟩
    have hs : y.weights 0 + ∑ i : Fin (n + 1), y.weights i.succ = 1 := by
      rw [← Fin.sum_univ_succ]; exact y.total_of_fintype
    suffices ∃ z : StdSimplex ℝ (Fin (n + 1)), conePoint t z = y by
      obtain ⟨z, hz⟩ := this
      obtain ⟨u, rfl⟩ := cubeSimplex_surjective n z
      exact ⟨Fin.cons t u, hz⟩
    by_cases h : y.weights 0 = 1
    · refine ⟨StdSimplex.single 0, simplex_ext fun i ↦ ?_⟩
      have h0 : ∀ i : Fin (n + 1), y.weights i.succ = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ y.weights_nonneg i.succ).1
          (by linarith) i (Finset.mem_univ i)
      refine Fin.cases rfl (fun j ↦ ?_) i
      rw [conePoint_succ, h0]
      simp [t, h]
    · have hne : 1 - y.weights 0 ≠ 0 := sub_ne_zero.2 fun h' ↦ h h'.symm
      refine ⟨simplexMk (fun i ↦ y.weights i.succ / (1 - y.weights 0)) ⟨fun i ↦
        div_nonneg (y.weights_nonneg _) (sub_nonneg.2 (y.weights_apply_le_one 0)), ?_⟩,
          simplex_ext fun i ↦ ?_⟩
      · rw [← Finset.sum_div, div_eq_one_iff_eq hne]
        linarith
      · refine Fin.cases rfl (fun j ↦ ?_) i
        rw [conePoint_succ]
        exact mul_div_cancel₀ _ hne

/-- A simplex with constant boundary in a subspace with trivial cubical homotopy bounds there. -/
private theorem exists_cone_filler {X : Type*} [TopologicalSpace X] (F : Set X) (e : F) {n : ℕ}
    (hF : Subsingleton (HomotopyGroup (Fin n) F e))
    (a : C(StdSimplex ℝ (Fin (n + 1)), X)) (ha : ∀ y, a y ∈ F)
    (hb : ∀ y, (∃ j, y.weights j = 0) → a y = e) :
    ∃ w : C(StdSimplex ℝ (Fin (n + 2)), X), (∀ y, w y ∈ F) ∧
      (∀ y, w (StdSimplex.map (Fin.succAbove 0) y) = a y) ∧
      ∀ y, (∃ j : Fin (n + 1), y.weights j.succ = 0) → w y = e := by
  let g : GenLoop (Fin n) F e := ⟨⟨fun u ↦ ⟨a (cubeSimplex n u), ha _⟩,
    (a.continuous.comp (continuous_cubeSimplex n)).subtype_mk _⟩, fun u hu ↦
      Subtype.ext (hb _ ((cubeSimplex_boundary_iff n u).2 hu))⟩
  obtain ⟨H⟩ : GenLoop.Homotopic g GenLoop.const :=
    Quotient.exact (Subsingleton.elim (α := HomotopyGroup (Fin n) F e) ⟦g⟧ ⟦GenLoop.const⟧)
  have : T2Space (StdSimplex ℝ (Fin (n + 1 + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1 + 1))).t2Space
  let c : C(Fin (n + 1) → I, StdSimplex ℝ (Fin (n + 1 + 1))) :=
    ⟨cubeSimplex (n + 1), continuous_cubeSimplex (n + 1)⟩
  have hq : Topology.IsQuotientMap c :=
    c.continuous.isClosedMap.isQuotientMap c.continuous (cubeSimplex_surjective (n + 1))
  let K : C(Fin (n + 1) → I, X) := ⟨fun u ↦ (H (u 0, Fin.tail u) : F),
    continuous_subtype_val.comp (H.continuous.comp ((continuous_apply 0).prodMk
      (continuous_pi fun i ↦ continuous_apply i.succ)))⟩
  have hK1 (u : Fin (n + 1) → I) (hu : u 0 = 1) : K u = e := by
    change (H (u 0, Fin.tail u) : F).1 = e
    rw [hu, H.apply_one]; rfl
  have hKb (u : Fin (n + 1) → I) (hu : Fin.tail u ∈ Cube.boundary (Fin n)) : K u = e := by
    change (H (u 0, Fin.tail u) : F).1 = e
    rw [H.eq_fst _ hu]
    exact congrArg Subtype.val (g.2 _ hu)
  have hK : ∀ u w, cubeSimplex (n + 1) u = cubeSimplex (n + 1) w → K u = K w := by
    intro u w h
    obtain ⟨h₀, h₁ | h₁⟩ := cubeSimplex_succ_eq h
    · rw [hK1 u h₁, hK1 w (h₀ ▸ h₁)]
    · obtain h₂ | ⟨h₂, h₃⟩ := cubeSimplex_eq n _ _ h₁
      · change (H (u 0, Fin.tail u) : F).1 = (H (w 0, Fin.tail w) : F).1
        rw [h₀, h₂]
      · rw [hKb u h₂, hKb w h₃]
  let w := hq.lift K fun u w h ↦ hK u w h
  have hw (u) : w (cubeSimplex (n + 1) u) = K u :=
    congrFun (congrArg DFunLike.coe (hq.lift_comp K fun u w h ↦ hK u w h)) u
  refine ⟨w, fun y ↦ ?_, fun y ↦ ?_, fun y ⟨j, hj⟩ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := cubeSimplex_surjective (n + 1) y
    rw [hw]
    exact (H (u 0, Fin.tail u) : F).2
  · obtain ⟨u, rfl⟩ := cubeSimplex_surjective n y
    have h : StdSimplex.map (Fin.succAbove 0) (cubeSimplex n u) =
        cubeSimplex (n + 1) (Fin.cons 0 u) := by
      apply simplex_ext
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [map_succAbove_weights_self]; rfl
      · have := map_weights_apply (Fin.succAbove_right_injective (p := (0 : Fin (n + 2))))
          (cubeSimplex n u) j
        refine this.trans ?_
        change _ = (1 - ((0 : I) : ℝ)) * (cubeSimplex n u).weights j
        simp
    rw [h, hw]
    change (H (0, u) : F).1 = _
    rw [H.apply_zero]
    rfl
  · obtain ⟨u, rfl⟩ := cubeSimplex_surjective (n + 1) y
    rw [hw]
    obtain h | h := mul_eq_zero.1 ((conePoint_succ _ _ j).symm.trans hj)
    · exact hK1 u (Subtype.ext (sub_eq_zero.1 h).symm)
    · exact hKb u ((cubeSimplex_boundary_iff n _).1 ⟨j, h⟩)

end CubeSimplex

/-! ### Weak homotopy equivalences and their fibres -/

section Fibres

open CategoryTheory Limits MonoidalCategory Opposite Set HomotopyGroup TopCat
open scoped Topology Topology.Homotopy unitInterval
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

section Weak

/-- A homotopy equivalence is a weak homotopy equivalence. -/
private theorem isWeakHomotopyEquivalence_of_homotopyEquiv {X Y : TopCat.{v}}
    (e : ContinuousMap.HomotopyEquiv X Y) : IsWeakHomotopyEquivalence (ofHom e.toFun) := by
  rw [isWeakHomotopyEquivalence_iff_bijective]
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨G⟩ := e.right_inv
  refine ⟨⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩,
    fun x n ↦ mapOfEqMonoidHom_bijective_of_homotopyEquiv e n x⟩
  · obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨q, rfl⟩ := ZerothHomotopy.mk_surjective b
    have h : Joined (e.toFun p) (e.toFun q) := Quotient.exact hab
    exact Quotient.sound (Joined.trans ⟨(H.evalAt p).symm⟩
      ((h.map e.invFun.continuous).trans ⟨H.evalAt q⟩))
  · obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ⟨.mk (e.invFun p), Quotient.sound ⟨G.evalAt p⟩⟩

/-- Weak homotopy equivalences are invariant under homotopy. -/
private theorem isWeakHomotopyEquivalence_of_homotopic {X Y : TopCat.{v}} {f g : X ⟶ Y}
    (H : f.hom.Homotopic g.hom) (hf : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence g := by
  rw [isWeakHomotopyEquivalence_iff_bijective] at hf ⊢
  obtain ⟨H⟩ := H
  refine ⟨?_, fun x n ↦ ?_⟩
  · convert hf.1 using 1
    funext a
    obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact Quotient.sound ⟨(H.evalAt p).symm⟩
  · exact (Function.Bijective.of_comp_iff' (changeBasepointMulEquiv n (H.evalAt x)).bijective _).1
      (mapOfEq_eq_changeBasepoint_comp (n := n + 1) H x ▸ hf.2 x n)

private theorem isWeakHomotopyEquivalence_comp {X Y Z : TopCat.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsWeakHomotopyEquivalence f) (hg : IsWeakHomotopyEquivalence g) :
    IsWeakHomotopyEquivalence (f ≫ g) := by
  rw [isWeakHomotopyEquivalence_iff_bijective] at hf hg ⊢
  refine ⟨?_, fun x n ↦ ?_⟩
  · convert hg.1.comp hf.1 using 1
    exact funext (zerothHomotopyMap_comp_apply f g)
  · exact (congrArg Function.Bijective (mapOfEq_comp (N := Fin (n + 1)) g.hom f.hom (x := x)
      rfl rfl)).mpr ((hg.2 (f x) n).comp (hf.2 x n))

/-- A map is a weak homotopy equivalence if its composite with a homotopy equivalence is. -/
private theorem isWeakHomotopyEquivalence_of_comp {X Y Z : TopCat.{v}}
    (e : ContinuousMap.HomotopyEquiv X Y) {g : Y ⟶ Z}
    (h : IsWeakHomotopyEquivalence (ofHom e.toFun ≫ g)) : IsWeakHomotopyEquivalence g := by
  refine isWeakHomotopyEquivalence_of_homotopic ?_
    (isWeakHomotopyEquivalence_comp (isWeakHomotopyEquivalence_of_homotopyEquiv e.symm) h)
  exact (ContinuousMap.Homotopic.refl g.hom).comp e.right_inv

end Weak

section Fibre

variable {A X : TopCat.{v}} (f : A ⟶ X)

/-- The map of based loop spaces. -/
private def loopMap (x : A) : C(_root_.Path x x, _root_.Path (f x) (f x)) :=
  ⟨fun p ↦ p.map f.hom.continuous, _root_.Path.continuous_uncurry_iff.1
    (f.hom.continuous.comp (_root_.Path.continuous_uncurry_iff.2 continuous_id))⟩

private theorem loopMap_refl (x : A) : loopMap f x (.refl x) = .refl (f x) := rfl

/-- A weak equivalence is surjective on the homotopy classes of the loop spaces. -/
private theorem exists_loop_class (hf : IsWeakHomotopyEquivalence f) (x : A) (n : ℕ)
    (z : π_ n (_root_.Path (f x) (f x)) (.refl (f x))) :
    ∃ y, mapOfEq (loopMap f x) (loopMap_refl f x) y = z := by
  obtain ⟨y, hy⟩ := (((isWeakHomotopyEquivalence_iff_bijective f).1 hf).2 x n).surjective
    (loopDegreeEquiv n (f x) z)
  refine ⟨(loopDegreeEquiv n x).symm y, (loopDegreeEquiv n (f x)).injective (Eq.trans ?_ hy)⟩
  obtain ⟨w, rfl⟩ := (loopDegreeEquiv n x).surjective y
  rw [Equiv.symm_apply_apply]
  induction w using Quotient.inductionOn with | h p => ?_
  rw [mapOfEq_mk, loopDegreeEquiv_mk, loopDegreeEquiv_mk]
  rfl

/-- The path stored by a point of a homotopy fibre. -/
private def fibrePath {b : X} (p : homotopyFiber f b) :
    _root_.Path (f (homotopyFiberToTotal f b p)) b where
  toFun t := homotopyFiberPath f b p (I.homeomorph.symm t)
  continuous_toFun := (homotopyFiberPath f b p).continuous.comp I.homeomorph.symm.continuous
  source' := ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f (TopCat.const b)) p
  target' := ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f (TopCat.const b)) p

/-- The images of loops of the source contract in the homotopy fibre, relative to the constant
loop. -/
private theorem loopMap_homotopicRel_const (x : A) :
    ((loopToHomotopyFiber f x).comp (loopMap f x)).HomotopicRel
      (ContinuousMap.const _ (homotopyFiberBase f x)) {.refl x} := by
  let W := TopCat.of (unitInterval × _root_.Path x x)
  have hev : Continuous fun z : _root_.Path x x × unitInterval ↦ z.1 z.2 :=
    _root_.Path.continuous_uncurry_iff.2 continuous_id
  -- at time `t` the loop is evaluated from `t` on
  let c (t : unitInterval) (s : TopCat.I.{v}) : unitInterval := σ (σ t * σ (I.homeomorph s))
  have hc : Continuous fun z : unitInterval × TopCat.I.{v} ↦ c z.1 z.2 :=
    unitInterval.continuous_symm.comp ((unitInterval.continuous_symm.comp continuous_fst).mul
      (unitInterval.continuous_symm.comp (I.homeomorph.continuous.comp continuous_snd)))
  let a : W ⟶ A := ofHom ⟨fun z ↦ z.2 z.1, hev.comp continuous_swap⟩
  let p : W ⟶ pathObject X := ofHom (ContinuousMap.curry ⟨fun z ↦ f (z.1.2 (c z.1.1 z.2)),
    f.hom.continuous.comp (hev.comp ((continuous_snd.comp continuous_fst).prodMk
      (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))⟩)
  let u : W ⟶ TopCat.of PUnit.{v + 1} := TopCat.const PUnit.unit
  let G := homotopyPullbackLift f (TopCat.const (f x)) a u p
    (fun w ↦ by change f (w.2 (c w.1 0)) = f (w.2 w.1); simp [c])
    (fun w ↦ by change f (w.2 (c w.1 1)) = f x; simp [c])
  have hG (w : W) (y : homotopyFiber f (f x)) (h₁ : a w = homotopyFiberToTotal f (f x) y)
      (h₂ : p w = homotopyFiberPath f (f x) y) : G w = y :=
    homotopyPullback_point_ext _ _ ((homotopyPullbackLift_left _ _ _ _ _ _ _ _).trans h₁)
      (Subsingleton.elim _ _) ((homotopyPullbackLift_path _ _ _ _ _ _ _ _).trans h₂)
  refine ⟨⟨⟨G.hom, fun ω ↦ hG _ _ ?_ ?_, fun ω ↦ hG _ _ ?_ ?_⟩, ?_⟩⟩
  · exact ω.source.trans (loopToHomotopyFiber_total f x _).symm
  · refine Eq.trans ?_ (loopToHomotopyFiber_path f x _).symm
    ext s
    change f (ω (c 0 s)) = f (ω (I.homeomorph s))
    simp [c]
  · exact ω.target.trans (homotopyFiberBase_total f x).symm
  · refine Eq.trans ?_ (homotopyFiberBase_path f x).symm
    ext s
    change f (ω (c 1 s)) = f x
    simp [c]
  · rintro t _ rfl
    refine hG _ _ (loopToHomotopyFiber_total f x _).symm
      (Eq.trans ?_ (loopToHomotopyFiber_path f x _).symm)
    ext s
    rfl

/-- The homotopy fibres of a weak equivalence have trivial homotopy at the points given by the
source. -/
private theorem subsingleton_homotopyFiber (hf : IsWeakHomotopyEquivalence f) (x : A) (n : ℕ) :
    Subsingleton (π_ n (homotopyFiber f (f x)) (homotopyFiberBase f x)) := by
  have hf' := (isWeakHomotopyEquivalence_iff_bijective f).1 hf
  -- every class comes from the loop space of the base
  have h₁ (c : π_ n (homotopyFiber f (f x)) (homotopyFiberBase f x)) :
      ∃ z, mapOfEq (loopToHomotopyFiber f x) (loopToHomotopyFiber_refl f x) z = c := by
    obtain _ | n := n
    · obtain ⟨p, hp⟩ := ZerothHomotopy.mk_surjective (pi0EquivZerothHomotopy c)
      have hc : pi0EquivZerothHomotopy c ∈
          range (zerothHomotopyMap (ofHom (loopToHomotopyFiber f x))) := by
        rw [loopToHomotopyFiber_range_components, ← hp]
        exact hf'.1.injective (ZerothHomotopy.sound (fibrePath f p))
      obtain ⟨z, hz⟩ := hc
      obtain ⟨w, rfl⟩ := (pi0EquivZerothHomotopy (x := _root_.Path.refl (f x))).surjective z
      refine ⟨w, pi0EquivZerothHomotopy.injective (Eq.trans ?_ hz)⟩
      induction w using Quotient.inductionOn with | h _ => rfl
    · have hc : c ∈ (mapOfEqMonoidHom (homotopyFiberToTotal f (f x)).hom
          (homotopyFiberBase_total f x)).ker := by
        have h : mapOfEqMonoidHom (homotopyFiberToTotal f (f x)).hom
            (homotopyFiberBase_total f x) c ∈ (mapOfEqMonoidHom f.hom (x := x) rfl).ker :=
          homotopyFiber_range_eq_ker f n x ▸ ⟨c, rfl⟩
        exact (hf'.2 x n).injective (h.trans (map_one _).symm)
      rwa [← loopToHomotopyFiber_range_eq_ker f n x] at hc
  -- the loop space of the source gives the trivial class
  have h₂ (c : π_ n (homotopyFiber f (f x)) (homotopyFiberBase f x)) : c = ⟦GenLoop.const⟧ := by
    obtain ⟨z, rfl⟩ := h₁ c
    obtain ⟨y, rfl⟩ := exists_loop_class f hf x n z
    refine (congrFun (mapOfEq_comp (N := Fin n) (loopToHomotopyFiber f x) (loopMap f x)
      (loopToHomotopyFiber_refl f x) (loopMap_refl f x)) y).symm.trans ?_
    induction y using Quotient.inductionOn with | h p => ?_
    obtain ⟨H⟩ := loopMap_homotopicRel_const f x
    exact Quotient.sound ⟨⟨H.toHomotopy.compContinuousMap p.1, fun t u hu ↦
      H.eq_fst t (p.2 u hu)⟩⟩
  exact ⟨fun c d ↦ (h₂ c).trans (h₂ d).symm⟩

/-- The fibres of a fibration which is a weak equivalence have trivial homotopy. -/
private theorem subsingleton_fibre (hf : IsWeakHomotopyEquivalence f)
    (hl : ∀ W : TopCat.{v}, HasLiftingProperty (TopCat.ι₀ (X := W)) f) (x : A) (n : ℕ) :
    Subsingleton (π_ n (f ⁻¹' {f x}) ⟨x, rfl⟩) := by
  let e := fiberEquivHomotopyFiber f hl (f x)
  have he : e ⟨x, rfl⟩ = homotopyFiberBase f x := homotopyPullback_point_ext _ _
    ((fiberEquivHomotopyFiber_total f hl _ _).trans (homotopyFiberBase_total f x).symm)
    (Subsingleton.elim _ _)
    ((fiberEquivHomotopyFiber_path f hl _ _).trans (homotopyFiberBase_path f x).symm)
  let F := TopCat.of (f ⁻¹' {f x})
  have : Nonempty F := ⟨⟨x, rfl⟩⟩
  have h := (isWeakHomotopyEquivalence_iff_forall_pi _).1
    (isWeakHomotopyEquivalence_of_homotopyEquiv (X := F) e) ⟨x, rfl⟩ n
  have : Subsingleton (π_ n (homotopyFiber f (f x)) (e ⟨x, rfl⟩)) :=
    he ▸ subsingleton_homotopyFiber f hf x n
  exact h.injective.subsingleton

/-- The mapping path fibration of a weak equivalence is a weak equivalence. -/
private theorem isWeakHomotopyEquivalence_mappingPath (hf : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence (homotopyPullbackRight f (𝟙 X)) := by
  let N := homotopyPullback f (𝟙 X)
  let W := TopCat.of (unitInterval × N)
  let q := homotopyPullbackPath f (𝟙 X)
  have hq₀ (w : N) : q w 0 = f (homotopyPullbackLeft f (𝟙 X) w) :=
    ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f (𝟙 X)) w
  have hq₁ (w : N) : q w 1 = homotopyPullbackRight f (𝟙 X) w :=
    ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f (𝟙 X)) w
  have hev : Continuous fun z : C(TopCat.I, X) × TopCat.I ↦ z.1 z.2 := continuous_eval
  -- shorten the stored path
  let p : W ⟶ pathObject X := ofHom (ContinuousMap.curry
    ⟨fun z ↦ q z.1.2 (I.homeomorph.symm (z.1.1 * I.homeomorph z.2)), hev.comp
      ((q.hom.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
        (I.homeomorph.symm.continuous.comp ((continuous_fst.comp continuous_fst).mul
          (I.homeomorph.continuous.comp continuous_snd))))⟩)
  let G := homotopyPullbackLift f (𝟙 X) (ofHom ContinuousMap.snd ≫ homotopyPullbackLeft f (𝟙 X))
    (ofHom ⟨fun z ↦ q z.2 (I.homeomorph.symm z.1), hev.comp
      ((q.hom.continuous.comp continuous_snd).prodMk
        (I.homeomorph.symm.continuous.comp continuous_fst))⟩) p
    (fun w ↦ by
      refine Eq.trans ?_ (hq₀ w.2)
      change q w.2 (I.homeomorph.symm (w.1 * I.homeomorph.{v} 0)) = _
      rw [I.homeomorph_zero, mul_zero, ← I.homeomorph_zero, Homeomorph.symm_apply_apply])
    (fun w ↦ by
      change q w.2 (I.homeomorph.symm (w.1 * I.homeomorph.{v} 1)) = _
      rw [I.homeomorph_one, mul_one]; rfl)
  let e : ContinuousMap.HomotopyEquiv A N :=
    ⟨(mappingPathInclusion f).hom, (homotopyPullbackLeft f (𝟙 X)).hom, by
      convert ContinuousMap.Homotopic.refl _ using 1
      ext x
      exact (mappingPathInclusion_left f x).symm, ⟨⟨G.hom, fun w ↦ ?_, fun w ↦ ?_⟩⟩⟩
  · refine isWeakHomotopyEquivalence_of_comp e ?_
    convert hf using 1
    exact ConcreteCategory.hom_ext _ _ (mappingPathInclusion_endpoint f)
  · refine homotopyPullback_point_ext _ _ ((homotopyPullbackLift_left _ _ _ _ _ _ _ _).trans
      (mappingPathInclusion_left f _).symm) ((homotopyPullbackLift_right _ _ _ _ _ _ _ _).trans ?_)
      ((homotopyPullbackLift_path _ _ _ _ _ _ _ _).trans ?_)
    · refine Eq.trans ?_ ((hq₀ w).trans (mappingPathInclusion_endpoint f _).symm)
      change q w (I.homeomorph.symm 0) = _
      rw [← I.homeomorph_zero, Homeomorph.symm_apply_apply]
    · refine Eq.trans ?_ (mappingPathInclusion_path f _).symm
      ext s
      change q w (I.homeomorph.symm (0 * I.homeomorph s)) = f _
      rw [zero_mul, ← I.homeomorph_zero, Homeomorph.symm_apply_apply]
      exact hq₀ w
  · refine homotopyPullback_point_ext _ _ (homotopyPullbackLift_left _ _ _ _ _ _ _ _)
      ((homotopyPullbackLift_right _ _ _ _ _ _ _ _).trans ?_)
      ((homotopyPullbackLift_path _ _ _ _ _ _ _ _).trans ?_)
    · refine Eq.trans ?_ (hq₁ w)
      change q w (I.homeomorph.symm 1) = _
      rw [← I.homeomorph_one, Homeomorph.symm_apply_apply]
    · ext s
      change q w (I.homeomorph.symm (1 * I.homeomorph s)) = q w s
      rw [one_mul, Homeomorph.symm_apply_apply]

end Fibre

end Fibres

/-! ### Singular complexes of trivial fibrations -/

section TrivialFibration

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra Convexity Set TopCat
open scoped Simplicial SSet.modelCategoryQuillen
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

private theorem simplexMap_const {X : TopCat.{v}} {n : ℕ} (s : (toSSet.obj X) _⦋0⦌)
    (y : StdSimplex ℝ (Fin (n + 1))) :
    simplexMap (SSet.const (X := Δ[n]) s) y = toSSetObj₀Equiv s := by
  change simplexMap (SSet.const s) y = X.toSSetObjEquiv (op ⦋0⦌) s default
  have h := simplexMap_precomp (X := X) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
    (SSet.yonedaEquiv.symm s) y
  have h1 : SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm s =
      SSet.const (X := Δ[n]) s := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h1] at h
  rw [h]
  change X.toSSetObjEquiv (op ⦋0⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s)) _ = _
  rw [Equiv.apply_symm_apply]
  exact congrArg _ (Subsingleton.elim _ _)

private theorem simplexMap_eq_of_boundary {X : TopCat.{v}} {n : ℕ}
    (a : (Δ[n] : SSet.{v}) ⟶ toSSet.obj X) (s : (toSSet.obj X) _⦋0⦌)
    (h : ∂Δ[n].ι ≫ a = SSet.const s) (y : StdSimplex ℝ (Fin (n + 1)))
    (hy : ∃ j, y.weights j = 0) : simplexMap a y = toSSetObj₀Equiv s := by
  obtain ⟨j, hj⟩ := hy
  obtain _ | n := n
  · exact absurd hj (StdSimplex.fin1_pos y j).ne'
  · obtain ⟨y, rfl⟩ := StdSimplex.face_factor_succAbove y j hj
    refine (simplexMap_precomp (SimplexCategory.δ j) a y).symm.trans ?_
    have h₁ : SSet.stdSimplex.map (SimplexCategory.δ j) ≫ a = SSet.const s := by
      have h₂ : SSet.stdSimplex.map (SimplexCategory.δ j) = SSet.boundary.ι j ≫ ∂Δ[n + 1].ι := rfl
      rw [h₂, Category.assoc, h, SSet.comp_const]
    rw [h₁, simplexMap_const]

/-- The singular complex of a fibration which is a weak equivalence lifts against all boundary
inclusions. -/
private theorem rlp_toSSet_map {E B : TopCat.{v}} (p : E ⟶ B)
    (hl : ∀ W : TopCat.{v}, HasLiftingProperty (TopCat.ι₀ (X := W)) p)
    (hp : IsWeakHomotopyEquivalence p) :
    SSet.modelCategoryQuillen.I.rlp (toSSet.map p) := by
  have := fibration_toSSet_map p hl
  apply rlp_boundary_of_fillers
  · intro t
    obtain ⟨x, ⟨γ⟩⟩ := hp.1 (simplexMap t (StdSimplex.single 0))
    let e := FiberTransport.endpoint p hl γ ⟨x, rfl⟩
    refine ⟨simplexMap.symm (.const _ e.1), simplexMap.injective ?_⟩
    ext y
    rw [simplexMap_postcomp, Equiv.apply_symm_apply]
    exact e.2.trans (congrArg (simplexMap t) (Subsingleton.elim (α := StdSimplex ℝ (Fin 1)) _ _))
  · intro s n a ha hb
    let e := toSSetObj₀Equiv s
    obtain ⟨w, hw, hw₀, hw₁⟩ := exists_cone_filler (p ⁻¹' {p e}) ⟨e, rfl⟩
      (subsingleton_fibre p hp hl e n) (simplexMap a) (fun y ↦ by
        refine (simplexMap_postcomp _ _ _).symm.trans
          ((congrArg (fun c ↦ simplexMap c y) ha).trans ?_)
        exact simplexMap_const _ _)
      (simplexMap_eq_of_boundary a s hb)
    refine ⟨simplexMap.symm w, simplexMap.injective ?_, fun j ↦ simplexMap.injective ?_,
      simplexMap.injective ?_⟩ <;> ext y
    · refine (simplexMap_precomp _ _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact hw₀ y
    · refine (simplexMap_precomp _ _ _).trans ?_
      rw [Equiv.apply_symm_apply, simplexMap_const]
      exact hw₁ _ ⟨j, map_succAbove_weights_self _ _⟩
    · rw [simplexMap_postcomp, Equiv.apply_symm_apply, simplexMap_const]
      exact hw y

end TrivialFibration

/-! ### Deformation retracts after realization -/

section Retract

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra Set TopCat
open scoped Simplicial SSet.modelCategoryQuillen Topology
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

/-- The inclusion of a space in its path object by constant paths. -/
private def constPath (X : TopCat.{v}) : X ⟶ pathObject X :=
  ofHom ⟨fun x ↦ ContinuousMap.const _ x, ContinuousMap.continuous_const'⟩

private theorem constPath_natural {X Y : TopCat.{v}} (f : X ⟶ Y) :
    constPath X ≫ pathObjectMap f = f ≫ constPath Y := rfl

/-- The realization of `i` is the inclusion of a strong deformation retract: `r` is a retraction
and `h` a homotopy from `|i| ∘ r` to the identity, stationary on `|K|`. Both are given by their
adjoint maps into singular complexes. -/
private def IsDeformationRetract {K L : SSet.{v}} (i : K ⟶ L) : Prop :=
  ∃ (r : L ⟶ toSSet.obj |K|) (h : L ⟶ toSSet.obj (pathObject |L|)),
    i ≫ r = sSetTopAdj.unit.app K ∧
    h ≫ toSSet.map (pathEvalZero _) = r ≫ toSSet.map (SSet.toTop.map i) ∧
    h ≫ toSSet.map (pathEvalOne _) = sSetTopAdj.unit.app L ∧
    i ≫ h = sSetTopAdj.unit.app K ≫ toSSet.map (SSet.toTop.map i ≫ constPath _)

/-- A map lifting against the singular complex of the mapping path fibration of its realization is a
deformation retract after realization. -/
private theorem isDeformationRetract_of_lift {K L : SSet.{v}} (i : K ⟶ L)
    [HasLiftingProperty i (toSSet.map (homotopyPullbackRight (SSet.toTop.map i) (𝟙 |L|)))] :
    IsDeformationRetract i := by
  let f := SSet.toTop.map i
  let c : |K| ⟶ homotopyPullback f (𝟙 |L|) := homotopyPullbackLift f (𝟙 |L|) (𝟙 _) f
    (f ≫ constPath _) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hc1 : c ≫ homotopyPullbackLeft f (𝟙 |L|) = 𝟙 _ :=
    ConcreteCategory.hom_ext _ _ (homotopyPullbackLift_left _ _ _ _ _ _ _)
  have hc2 : c ≫ homotopyPullbackRight f (𝟙 |L|) = f :=
    ConcreteCategory.hom_ext _ _ (homotopyPullbackLift_right _ _ _ _ _ _ _)
  have hc3 : c ≫ homotopyPullbackPath f (𝟙 |L|) = f ≫ constPath _ :=
    ConcreteCategory.hom_ext _ _ (homotopyPullbackLift_path _ _ _ _ _ _ _)
  have sq : CommSq (sSetTopAdj.unit.app K ≫ toSSet.map c) i
      (toSSet.map (homotopyPullbackRight f (𝟙 |L|))) (sSetTopAdj.unit.app L) := ⟨by
    rw [Category.assoc, ← Functor.map_comp, hc2]
    exact (sSetTopAdj.unit.naturality i).symm⟩
  refine ⟨sq.lift ≫ toSSet.map (homotopyPullbackLeft f (𝟙 |L|)),
    sq.lift ≫ toSSet.map (homotopyPullbackPath f (𝟙 |L|)), ?_, ?_, ?_, ?_⟩
  · rw [sq.fac_left_assoc, Category.assoc, ← Functor.map_comp, hc1,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  · rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      homotopyPullbackPath_evalZero]
  · rw [Category.assoc, ← Functor.map_comp, homotopyPullbackPath_evalOne, Category.comp_id,
      sq.fac_right]
  · rw [sq.fac_left_assoc, Category.assoc, ← Functor.map_comp, hc3]

/-- A monomorphism which is a weak equivalence is a deformation retract after realization. -/
private theorem isDeformationRetract_of_mono {K L : SSet.{v}} (i : K ⟶ L) [Mono i]
    (hi : WeakEquivalence i) : IsDeformationRetract i := by
  have h := rlp_toSSet_map _ (mappingPathProjection_hasLiftingProperty (SSet.toTop.map i))
    (isWeakHomotopyEquivalence_mappingPath _ hi)
  rw [← SSet.rlp_monomorphisms] at h
  have := h i (MorphismProperty.monomorphisms.infer_property i)
  exact isDeformationRetract_of_lift i

/-- An anodyne extension is a deformation retract after realization. -/
private theorem isDeformationRetract_of_anodyne {K L : SSet.{v}} (i : K ⟶ L)
    (hi : SSet.anodyneExtensions i) : IsDeformationRetract i := by
  have h := fibration_toSSet_map _ (mappingPathProjection_hasLiftingProperty (SSet.toTop.map i))
  have := hi _ ((HomotopicalAlgebra.fibration_iff _).1 h)
  exact isDeformationRetract_of_lift i

/-- Deformation retracts are stable under pushouts. -/
private theorem IsDeformationRetract.of_isPushout {K L K' L' : SSet.{v}} {i : K ⟶ L} {g : K ⟶ K'}
    {g' : L ⟶ L'} {i' : K' ⟶ L'} (sq : IsPushout i g g' i') (hi : IsDeformationRetract i) :
    IsDeformationRetract i' := by
  obtain ⟨r, h, h1, h2, h3, h4⟩ := hi
  have hg := sSetTopAdj.unit.naturality g
  have hg' := sSetTopAdj.unit.naturality g'
  have hi' := sSetTopAdj.unit.naturality i'
  dsimp only [Functor.id_map, Functor.comp_map] at hg hg' hi'
  have hw : SSet.toTop.map i ≫ SSet.toTop.map g' = SSet.toTop.map g ≫ SSet.toTop.map i' := by
    rw [← Functor.map_comp, ← Functor.map_comp, sq.w]
  let r' := sq.desc (r ≫ toSSet.map (SSet.toTop.map g)) (sSetTopAdj.unit.app K')
    (by rw [← Category.assoc, h1, hg])
  let h' := sq.desc (h ≫ toSSet.map (pathObjectMap (SSet.toTop.map g')))
    (sSetTopAdj.unit.app K' ≫ toSSet.map (SSet.toTop.map i' ≫ constPath _)) (by
      rw [← Category.assoc, h4, Category.assoc, ← Functor.map_comp, Category.assoc,
        constPath_natural, ← Category.assoc (SSet.toTop.map i), hw, Category.assoc,
        Functor.map_comp, ← Category.assoc, ← hg, Category.assoc])
  have r1 : g' ≫ r' = r ≫ toSSet.map (SSet.toTop.map g) := sq.inl_desc _ _ _
  have r2 : i' ≫ r' = sSetTopAdj.unit.app K' := sq.inr_desc _ _ _
  have k1 : g' ≫ h' = h ≫ toSSet.map (pathObjectMap (SSet.toTop.map g')) := sq.inl_desc _ _ _
  have k2 : i' ≫ h' = sSetTopAdj.unit.app K' ≫ toSSet.map (SSet.toTop.map i' ≫ constPath _) :=
    sq.inr_desc _ _ _
  refine ⟨r', h', r2, ?_, ?_, k2⟩
  · apply sq.hom_ext
    · rw [← Category.assoc, k1, Category.assoc, ← Functor.map_comp, pathObjectMap_evalZero,
        Functor.map_comp, ← Category.assoc, h2, ← Category.assoc, r1, Category.assoc,
        Category.assoc, ← toSSet.map_comp, ← toSSet.map_comp, hw]
    · rw [← Category.assoc, k2, Category.assoc, ← Functor.map_comp, ← Category.assoc i', r2]
      rfl
  · apply sq.hom_ext
    · rw [← Category.assoc, k1, Category.assoc, ← Functor.map_comp, pathObjectMap_evalOne,
        Functor.map_comp, ← Category.assoc, h3, hg']
    · rw [← Category.assoc, k2, Category.assoc, ← Functor.map_comp, hi']
      rfl

/-- The realization of a deformation retract is a homotopy equivalence. -/
private theorem IsDeformationRetract.exists_homotopyEquiv {K L : SSet.{v}} {i : K ⟶ L}
    (hi : IsDeformationRetract i) :
    ∃ e : ContinuousMap.HomotopyEquiv |K| |L|, e.toFun = (SSet.toTop.map i).hom := by
  obtain ⟨r, h, h1, h2, h3, -⟩ := hi
  let r' : |L| ⟶ |K| := (sSetTopAdj.homEquiv _ _).symm r
  let h' : |L| ⟶ pathObject |L| := (sSetTopAdj.homEquiv _ _).symm h
  have e1 : SSet.toTop.map i ≫ r' = 𝟙 _ := by
    rw [← Adjunction.homEquiv_naturality_left_symm, h1, Equiv.symm_apply_eq,
      Adjunction.homEquiv_id]
  have e2 : h' ≫ pathEvalZero _ = r' ≫ SSet.toTop.map i := by
    rw [← Adjunction.homEquiv_naturality_right_symm, h2, Adjunction.homEquiv_naturality_right_symm]
  have e3 : h' ≫ pathEvalOne _ = 𝟙 _ := by
    rw [← Adjunction.homEquiv_naturality_right_symm, h3, Equiv.symm_apply_eq,
      Adjunction.homEquiv_id]
  have hev : Continuous fun z : C(TopCat.I, |L|) × TopCat.I ↦ z.1 z.2 := continuous_eval
  refine ⟨⟨(SSet.toTop.map i).hom, r'.hom, ?_, ⟨⟨⟨fun z ↦ h' z.2 (I.homeomorph.symm z.1),
    hev.comp ((h'.hom.continuous.comp continuous_snd).prodMk
      (I.homeomorph.symm.continuous.comp continuous_fst))⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩, rfl⟩
  · have := congrArg TopCat.Hom.hom e1
    change (SSet.toTop.map i ≫ r').hom.Homotopic _
    rw [this]
    exact ContinuousMap.Homotopic.refl _
  · exact ConcreteCategory.congr_hom e2 x
  · exact ConcreteCategory.congr_hom e3 x

private theorem weakEquivalence_comp {K L M : SSet.{v}} {f : K ⟶ L} {g : L ⟶ M}
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) : WeakEquivalence (f ≫ g) := by
  change IsWeakHomotopyEquivalence (SSet.toTop.map (f ≫ g))
  rw [SSet.toTop.map_comp]
  exact isWeakHomotopyEquivalence_comp hf hg

/-- A deformation retract after realization is a weak equivalence. -/
private theorem IsDeformationRetract.weakEquivalence {K L : SSet.{v}} {i : K ⟶ L}
    (hi : IsDeformationRetract i) : WeakEquivalence i := by
  obtain ⟨e, he⟩ := hi.exists_homotopyEquiv
  exact (congrArg IsWeakHomotopyEquivalence (TopCat.hom_ext he)).mp
    (isWeakHomotopyEquivalence_of_homotopyEquiv e)

/-- Two out of three, when the first map is a deformation retract. -/
private theorem IsDeformationRetract.weakEquivalence_of_comp {K L M : SSet.{v}} {f : K ⟶ L}
    {g : L ⟶ M} (hf : IsDeformationRetract f) (hfg : WeakEquivalence (f ≫ g)) :
    WeakEquivalence g := by
  obtain ⟨e, he⟩ := hf.exists_homotopyEquiv
  refine isWeakHomotopyEquivalence_of_comp e ?_
  rw [show ofHom e.toFun = SSet.toTop.map f from TopCat.hom_ext he, ← SSet.toTop.map_comp]
  exact hfg

end Retract

/-! ### Path algebras -/

section PathAlgebra

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

variable {k : Type u} [CommRing k]

/-- The simplices of the path algebra: the families of simplices of `B` indexed by the simplices
of a prism and compatible with the simplicial operators. -/
private def pathSub (B : SAlg k) (j : SimplexCategoryᵒᵖ) :
    Subalgebra k (∀ c : SimplexCategoryᵒᵖ, (j ⟶ c) → (c.unop ⟶ ⦋1⦌) → B.obj c) where
  carrier := {b | ∀ (c d : SimplexCategoryᵒᵖ) (f : c ⟶ d) (a : j ⟶ c) (t : c.unop ⟶ ⦋1⦌),
    (B.map f).hom (b c a t) = b d (a ≫ f) (f.unop ≫ t)}
  mul_mem' hx hy c d f a t := by
    simp only [Pi.mul_apply, map_mul]
    rw [hx, hy]
  add_mem' hx hy c d f a t := by
    simp only [Pi.add_apply, map_add]
    rw [hx, hy]
  algebraMap_mem' r c d f a t := by
    simp only [Pi.algebraMap_apply, AlgHom.commutes]

/-- The path algebra in one simplicial degree. -/
private def pathObj (B : SAlg k) (j : SimplexCategoryᵒᵖ) : CommAlgCat.{u} k :=
  CommAlgCat.of k (pathSub B j)

/-- The value of a path at a simplex of the prism. -/
private def pathPr (B : SAlg k) (j c : SimplexCategoryᵒᵖ) (a : j ⟶ c) (t : c.unop ⟶ ⦋1⦌) :
    pathObj B j ⟶ B.obj c :=
  CommAlgCat.ofHom (((Pi.evalAlgHom k (fun _ : c.unop ⟶ ⦋1⦌ ↦ B.obj c) t).comp
    ((Pi.evalAlgHom k (fun _ : j ⟶ c ↦ (c.unop ⟶ ⦋1⦌) → B.obj c) a).comp
      (Pi.evalAlgHom k (fun c : SimplexCategoryᵒᵖ ↦ (j ⟶ c) → (c.unop ⟶ ⦋1⦌) → B.obj c) c))).comp
        (pathSub B j).val)

private theorem pathPr_map (B : SAlg k) (j : SimplexCategoryᵒᵖ) {c d : SimplexCategoryᵒᵖ}
    (a : j ⟶ c) (t : c.unop ⟶ ⦋1⦌) (f : c ⟶ d) :
    pathPr B j c a t ≫ B.map f = pathPr B j d (a ≫ f) (f.unop ≫ t) :=
  CommAlgCat.hom_ext (AlgHom.ext fun b ↦ b.2 c d f a t)

/-- The map into a path algebra with given values. -/
private def pathLift {B : SAlg k} {j : SimplexCategoryᵒᵖ} {C : CommAlgCat.{u} k}
    (p : ∀ c : SimplexCategoryᵒᵖ, (j ⟶ c) → (c.unop ⟶ ⦋1⦌) → (C ⟶ B.obj c))
    (hp : ∀ {c d : SimplexCategoryᵒᵖ} (f : c ⟶ d) (a : j ⟶ c) (t : c.unop ⟶ ⦋1⦌),
      p c a t ≫ B.map f = p d (a ≫ f) (f.unop ≫ t)) : C ⟶ pathObj B j :=
  CommAlgCat.ofHom (AlgHom.codRestrict (AlgHom.pi fun c ↦ AlgHom.pi fun a ↦
    AlgHom.pi fun t ↦ (p c a t).hom) (pathSub B j) fun x _ _ f a t ↦
      ConcreteCategory.congr_hom (hp f a t) x)

private theorem pathLift_pr {B : SAlg k} {j : SimplexCategoryᵒᵖ} {C : CommAlgCat.{u} k}
    (p : ∀ c : SimplexCategoryᵒᵖ, (j ⟶ c) → (c.unop ⟶ ⦋1⦌) → (C ⟶ B.obj c)) (hp)
    (c : SimplexCategoryᵒᵖ) (a : j ⟶ c) (t : c.unop ⟶ ⦋1⦌) :
    pathLift p hp ≫ pathPr B j c a t = p c a t := rfl

private theorem pathObj_hom_ext {B : SAlg k} {j : SimplexCategoryᵒᵖ} {C : CommAlgCat.{u} k}
    {f g : C ⟶ pathObj B j} (h : ∀ c a t, f ≫ pathPr B j c a t = g ≫ pathPr B j c a t) : f = g := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  funext c a t
  exact ConcreteCategory.congr_hom (h c a t) x

/-- The path algebra of a simplicial algebra: the simplicial mapping object `B ^ Δ[1]`. -/
private def pathAlg (B : SAlg k) : SAlg k where
  obj j := pathObj B j
  map {j j'} g := pathLift (fun c a t ↦ pathPr B j c (g ≫ a) t) fun f a t ↦ by
    rw [pathPr_map, Category.assoc]
  map_id j := pathObj_hom_ext fun c a t ↦ by
    rw [pathLift_pr, Category.id_comp, Category.id_comp]
  map_comp g g' := pathObj_hom_ext fun c a t ↦ by
    rw [pathLift_pr, Category.assoc, Category.assoc, pathLift_pr, pathLift_pr]

private theorem pathAlg_map_pr (B : SAlg k) {j j' : SimplexCategoryᵒᵖ} (g : j ⟶ j')
    (c : SimplexCategoryᵒᵖ) (a : j' ⟶ c) (t : c.unop ⟶ ⦋1⦌) :
    (pathAlg B).map g ≫ pathPr B j' c a t = pathPr B j c (g ≫ a) t := rfl

/-- The map of path algebras induced by a map of simplicial algebras. -/
private def pathMap {B C : SAlg k} (f : B ⟶ C) : pathAlg B ⟶ pathAlg C where
  app j := pathLift (fun c a t ↦ pathPr B j c a t ≫ f.app c) fun g a t ↦ by
    rw [Category.assoc, ← f.naturality, ← Category.assoc, pathPr_map]
  naturality j j' g := pathObj_hom_ext fun c a t ↦ by
    rw [Category.assoc, pathLift_pr, ← Category.assoc, pathAlg_map_pr, Category.assoc,
      pathAlg_map_pr, pathLift_pr]

private theorem pathMap_pr {B C : SAlg k} (f : B ⟶ C) (j c : SimplexCategoryᵒᵖ) (a : j ⟶ c)
    (t : c.unop ⟶ ⦋1⦌) : (pathMap f).app j ≫ pathPr C j c a t = pathPr B j c a t ≫ f.app c := rfl

private theorem pathAlg_hom_ext {B C : SAlg k} {f g : C ⟶ pathAlg B}
    (h : ∀ j c a t, f.app j ≫ pathPr B j c a t = g.app j ≫ pathPr B j c a t) : f = g :=
  NatTrans.ext (funext fun j ↦ pathObj_hom_ext (h j))

/-- The path algebra functor. -/
private def pathFunctor (k : Type u) [CommRing k] : SAlg k ⥤ SAlg k where
  obj := pathAlg
  map := pathMap
  map_id B := pathAlg_hom_ext fun j c a t ↦ by
    rw [pathMap_pr, NatTrans.id_app, NatTrans.id_app, Category.comp_id]
    exact (Category.id_comp _).symm
  map_comp f g := pathAlg_hom_ext fun j c a t ↦ by
    rw [pathMap_pr, NatTrans.comp_app, NatTrans.comp_app, Category.assoc, pathMap_pr,
      ← Category.assoc, ← Category.assoc, pathMap_pr]

/-- The inclusion of a simplicial algebra in its path algebra by constant paths. -/
private def pathConst (k : Type u) [CommRing k] : 𝟭 (SAlg k) ⟶ pathFunctor k where
  app B :=
    { app j := pathLift (fun c a _ ↦ B.map a) fun f a t ↦ (B.map_comp a f).symm
      naturality j j' g := pathObj_hom_ext fun c a t ↦ by
        exact (B.map_comp g a).symm }
  naturality B C f := pathAlg_hom_ext fun j c a t ↦ by
    exact (f.naturality a).symm

/-- The constant simplex at a vertex of the interval. -/
private def intervalPt (c : SimplexCategory) (e : Fin 2) : c ⟶ ⦋1⦌ := SimplexCategory.const c ⦋1⦌ e

/-- Evaluation of paths at the end `e`. -/
private def pathEval (k : Type u) [CommRing k] (e : Fin 2) : pathFunctor k ⟶ 𝟭 (SAlg k) where
  app B :=
    { app j := pathPr B j j (𝟙 j) (intervalPt _ e)
      naturality j j' g := by
        refine Eq.trans ?_ (pathPr_map B j (𝟙 j) (intervalPt _ e) g).symm
        refine (pathAlg_map_pr B g j' (𝟙 j') (intervalPt _ e)).trans ?_
        rw [Category.comp_id, Category.id_comp]
        rfl }
  naturality B C f := NatTrans.ext (funext fun j ↦ pathMap_pr f j j (𝟙 j) (intervalPt _ e))

private theorem pathConst_eval (B : SAlg k) (e : Fin 2) :
    (pathConst k).app B ≫ (pathEval k e).app B = 𝟙 B :=
  NatTrans.ext (funext fun j ↦ B.map_id j)

end PathAlgebra

/-! ### Homotopies of simplicial sets and of algebras -/

section Homotopy

open CategoryTheory Limits MonoidalCategory Opposite TopCat
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial SSet.modelCategoryQuillen

/-- The inclusion of an end of a cylinder is anodyne. -/
private theorem anodyneExtensions_cylEnd (X : SSet.{v}) (e : Fin 2) :
    SSet.anodyneExtensions (cylEnd (X := X) e) := by
  intro S T p hp
  have := (HomotopicalAlgebra.fibration_iff p).2 hp
  refine ⟨fun {u b} sq ↦ ?_⟩
  let g : ((⊥ : X.Subcomplex) : SSet) ⊗ Δ[1] ⟶ S :=
    { app m := ↾fun x ↦ x.1.2.elim
      naturality _ _ _ := by ext ⟨⟨_, h⟩, _⟩; exact h.elim }
  obtain ⟨l, h1, h2, -⟩ := exists_homotopy_lift p e (⊥ : X.Subcomplex) b u g sq.w
    (by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim) (by ext _ ⟨_, h⟩; exact h.elim)
  exact CommSq.HasLift.mk' ⟨l, h2, h1⟩

/-- The inclusions of the two ends of a cylinder have homotopic realizations. -/
private theorem homotopic_cylEnd (X : SSet.{v}) :
    (SSet.toTop.map (cylEnd (X := X) 0)).hom.Homotopic (SSet.toTop.map (cylEnd 1)).hom := by
  obtain ⟨e, he⟩ :=
    (isDeformationRetract_of_anodyne _ (anodyneExtensions_cylEnd X 1)).exists_homotopyEquiv
  let c (i : Fin 2) := (SSet.toTop.map (cylEnd (X := X) i)).hom
  let q := (SSet.toTop.map (CartesianMonoidalCategory.fst X Δ[1])).hom
  have hq (i : Fin 2) : q.comp (c i) = .id _ := by
    have h : SSet.toTop.map (cylEnd i) ≫
        SSet.toTop.map (CartesianMonoidalCategory.fst X Δ[1]) = 𝟙 _ := by
      rw [← SSet.toTop.map_comp]
      exact SSet.toTop.map_id X
    exact congrArg TopCat.Hom.hom h
  have h₁ : (ContinuousMap.id _).Homotopic ((c 1).comp e.invFun) := by
    change (ContinuousMap.id _).Homotopic ((SSet.toTop.map (cylEnd 1)).hom.comp e.invFun)
    rw [← he]
    exact e.right_inv.symm
  have h₂ : q.Homotopic e.invFun := by
    have h := (ContinuousMap.Homotopic.refl q).comp h₁
    rwa [← ContinuousMap.comp_assoc, hq, ContinuousMap.comp_id, ContinuousMap.id_comp] at h
  have h₃ := (h₁.trans ((ContinuousMap.Homotopic.refl (c 1)).comp h₂.symm)).comp (.refl (c 0))
  rwa [ContinuousMap.id_comp, ContinuousMap.comp_assoc, hq, ContinuousMap.comp_id] at h₃

/-- The realizations of the two ends of a homotopy are homotopic. -/
private theorem homotopic_ends {X Y : SSet.{v}} (H : X ⊗ Δ[1] ⟶ Y) :
    (SSet.toTop.map (cylEnd 0 ≫ H)).hom.Homotopic (SSet.toTop.map (cylEnd 1 ≫ H)).hom := by
  rw [SSet.toTop.map_comp, SSet.toTop.map_comp]
  exact (ContinuousMap.Homotopic.refl (SSet.toTop.map H).hom).comp (homotopic_cylEnd X)

/-- A map with a strict section and a simplicial homotopy in the other order is a weak
equivalence, and so is the section. -/
private theorem weakEquivalence_of_inverse {S T : SSet.{v}} (p : S ⟶ T) (s : T ⟶ S)
    (hs : s ≫ p = 𝟙 T) (H : S ⊗ Δ[1] ⟶ S) (h0 : cylEnd 0 ≫ H = p ≫ s) (h1 : cylEnd 1 ≫ H = 𝟙 S) :
    WeakEquivalence p ∧ WeakEquivalence s := by
  have h := homotopic_ends H
  rw [h0, h1, Functor.map_comp, SSet.toTop.map_id] at h
  let e : ContinuousMap.HomotopyEquiv |S| |T| :=
    ⟨(SSet.toTop.map p).hom, (SSet.toTop.map s).hom, h, by
      have h2 : SSet.toTop.map s ≫ SSet.toTop.map p = 𝟙 _ := by
        rw [← Functor.map_comp, hs, SSet.toTop.map_id]
      change (SSet.toTop.map s ≫ SSet.toTop.map p).hom.Homotopic _
      rw [h2]
      exact ContinuousMap.Homotopic.refl _⟩
  exact ⟨isWeakHomotopyEquivalence_of_homotopyEquiv e,
    isWeakHomotopyEquivalence_of_homotopyEquiv e.symm⟩

section Path

variable {k : Type u} [CommRing k]

/-- The minimum of a path parameter and a bound. -/
private def shorten {c j : SimplexCategory} (s : j ⟶ ⦋1⦌) (a : c ⟶ j) (t : c ⟶ ⦋1⦌) : c ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk (t.toOrderHom ⊓ (a ≫ s).toOrderHom)

/-- Constant paths are a weak equivalence of simplicial algebras. -/
private theorem pathConst_weakEquivalence (B : SAlg k) :
    AlgebraWeakEquivalence ((pathConst k).app B) := by
  let p := (underlying k).map ((pathEval k 0).app B)
  let s := (underlying k).map ((pathConst k).app B)
  let H : (underlying k).obj ((pathFunctor k).obj B) ⊗ Δ[1] ⟶
      (underlying k).obj ((pathFunctor k).obj B) :=
    { app j := ↾fun x ↦ ⟨fun c a t ↦ x.1.1 c a (shorten (SSet.stdSimplex.objEquiv x.2) a.unop t),
        fun c d f a t ↦ (x.1.2 c d f a _).trans rfl⟩
      naturality j j' g := by
        ext x
        apply Subtype.ext
        funext c a t
        rfl }
  refine (weakEquivalence_of_inverse p s ?_ H ?_ ?_).2
  · rw [← Functor.map_comp, pathConst_eval]
    exact (underlying k).map_id B
  · ext j b
    apply Subtype.ext
    funext c a t
    refine Eq.trans ?_ (b.2 j c a (𝟙 j) (intervalPt _ 0)).symm
    change b.1 c a (shorten _ a.unop t) = b.1 c (𝟙 j ≫ a) _
    rw [Category.id_comp]
    exact congrArg (b.1 c a) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
      min_eq_right (Fin.zero_le _))))
  · ext j b
    apply Subtype.ext
    funext c a t
    change b.1 c a (shorten _ a.unop t) = b.1 c a t
    exact congrArg (b.1 c a) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
      min_eq_left (Fin.le_last _))))

end Path

end Homotopy

/-! ### The boundary of a cylinder -/

section Cylinder

open CategoryTheory Limits MonoidalCategory Opposite TopCat
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial SSet.modelCategoryQuillen

private theorem mem_boundary_one {m : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{v}).obj m) :
    x ∈ ∂Δ[1].obj m ↔ ∃ e : Fin 2, x ∈ Λ[1, e].obj m := by
  refine ⟨fun h ↦ ?_, fun ⟨e, h⟩ ↦ horn_le_boundary 1 e _ h⟩
  obtain ⟨j, hj⟩ := mem_boundary.1 h
  exact ⟨1 - j, mem_horn.2 ⟨j, (by decide : ∀ j : Fin 2, j ≠ 1 - j) j, hj⟩⟩

/-- The inclusion of the end `e` of a cylinder in the pair of its ends. -/
private def boundaryEnd {X : SSet.{v}} (e : Fin 2) : X ⟶ X ⊗ (SSet.boundary.{v} 1 : SSet) :=
  CartesianMonoidalCategory.lift (𝟙 X) (SSet.Subcomplex.lift
    (SSet.const (SSet.stdSimplex.obj₀Equiv.{v}.symm e)) (by
      rintro n _ ⟨x, rfl⟩
      exact (mem_boundary_one _).2 ⟨e, (mem_horn_one e _).2 rfl⟩))

private theorem boundaryEnd_naturality {X Y : SSet.{v}} (e : Fin 2) (f : X ⟶ Y) :
    boundaryEnd e ≫ f ▷ _ = f ≫ boundaryEnd e := rfl

private theorem boundaryEnd_whiskerLeft {X : SSet.{v}} (e : Fin 2) :
    boundaryEnd e ≫ X ◁ (SSet.boundary.{v} 1).ι = cylEnd e := rfl

/-- The map given by `f e` on the end `e` of a cylinder. -/
private def boundaryDesc {X S : SSet.{v}} (f : Fin 2 → (X ⟶ S)) :
    X ⊗ (SSet.boundary.{v} 1 : SSet) ⟶ S where
  app m := ↾fun x ↦ (f (SSet.stdSimplex.asOrderHom x.2.1 0)).app m x.1
  naturality m m' g := by
    ext ⟨x, ⟨t, ht⟩⟩
    obtain ⟨e, he⟩ := (mem_boundary_one t).1 ht
    have h : SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{v}).map g t) 0 =
        SSet.stdSimplex.asOrderHom t 0 := by
      rw [(mem_horn_one e t).1 he]; rfl
    refine Eq.trans ?_ (NatTrans.naturality_apply (f (SSet.stdSimplex.asOrderHom t 0)) g x)
    change (f (SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{v}).map g t) 0)).app m' _ = _
    rw [h]
    rfl

private theorem boundaryEnd_boundaryDesc {X S : SSet.{v}} (f : Fin 2 → (X ⟶ S)) (e : Fin 2) :
    boundaryEnd e ≫ boundaryDesc f = f e := rfl

private theorem boundary_hom_ext {X S : SSet.{v}} {f g : X ⊗ (SSet.boundary.{v} 1 : SSet) ⟶ S}
    (h : ∀ e, boundaryEnd e ≫ f = boundaryEnd e ≫ g) : f = g := by
  ext m ⟨x, ⟨t, ht⟩⟩
  obtain ⟨e, he⟩ := (mem_boundary_one t).1 ht
  have h1 : (⟨t, ht⟩ : (SSet.boundary.{v} 1 : SSet).obj m) = ((boundaryEnd e).app m x).2 :=
    Subtype.ext ((mem_horn_one e t).1 he)
  rw [h1]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h e) m) x

/-- Deformation retracts are stable under products with two points. -/
private theorem IsDeformationRetract.whiskerRight_boundary {K L : SSet.{v}} {i : K ⟶ L}
    (hi : IsDeformationRetract i) :
    IsDeformationRetract (i ▷ (SSet.boundary.{v} 1 : SSet)) := by
  obtain ⟨r, h, h1, h2, h3, h4⟩ := hi
  have hu {X Y : SSet.{v}} (f : X ⟶ Y) : f ≫ sSetTopAdj.unit.app Y =
      sSetTopAdj.unit.app X ≫ toSSet.map (SSet.toTop.map f) := sSetTopAdj.unit.naturality f
  let r' := boundaryDesc fun e ↦ r ≫ toSSet.map (SSet.toTop.map (boundaryEnd e))
  let h' := boundaryDesc fun e ↦
    h ≫ toSSet.map (pathObjectMap (SSet.toTop.map (boundaryEnd (X := L) e)))
  have hr (e : Fin 2) : boundaryEnd e ≫ r' = r ≫ toSSet.map (SSet.toTop.map (boundaryEnd e)) := rfl
  have hh (e : Fin 2) : boundaryEnd e ≫ h' =
    h ≫ toSSet.map (pathObjectMap (SSet.toTop.map (boundaryEnd e))) := rfl
  refine ⟨r', h', boundary_hom_ext fun e ↦ ?_, boundary_hom_ext fun e ↦ ?_,
    boundary_hom_ext fun e ↦ ?_, boundary_hom_ext fun e ↦ ?_⟩
  · rw [← Category.assoc, boundaryEnd_naturality, Category.assoc, hr, ← Category.assoc, h1, hu]
  · rw [← Category.assoc, hh, Category.assoc, ← toSSet.map_comp, pathObjectMap_evalZero,
      toSSet.map_comp, ← Category.assoc, h2, ← Category.assoc, hr, Category.assoc, Category.assoc,
      ← toSSet.map_comp, ← toSSet.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      boundaryEnd_naturality]
  · rw [← Category.assoc, hh, Category.assoc, ← toSSet.map_comp, pathObjectMap_evalOne,
      toSSet.map_comp, ← Category.assoc, h3, hu]
  · rw [← Category.assoc, boundaryEnd_naturality, Category.assoc, hh, ← Category.assoc, h4,
      Category.assoc, ← toSSet.map_comp, Category.assoc, constPath_natural,
      ← Category.assoc (SSet.toTop.map i), ← SSet.toTop.map_comp, ← boundaryEnd_naturality,
      SSet.toTop.map_comp, Category.assoc,
      toSSet.map_comp, ← Category.assoc, ← hu, Category.assoc]

/-- Gluing a cylinder on a subcomplex to the two ends of the full cylinder: the inclusion of the
result in the full cylinder is a weak equivalence if the subcomplex inclusion is. -/
private theorem weakEquivalence_unionProd_boundary_ι {L : SSet.{v}} (A : L.Subcomplex)
    (hA : WeakEquivalence A.ι) : WeakEquivalence (A.unionProd (SSet.boundary.{v} 1)).ι := by
  have h1 : IsDeformationRetract (SSet.Subcomplex.unionProd.ι₂ A (SSet.boundary.{v} 1)) :=
    (isDeformationRetract_of_mono A.ι hA).whiskerRight_boundary.of_isPushout
      (SSet.Subcomplex.unionProd.isPushout A (SSet.boundary.{v} 1))
  refine h1.weakEquivalence_of_comp ?_
  rw [SSet.Subcomplex.unionProd.ι₂_ι]
  have hc (X : SSet.{v}) := isDeformationRetract_of_anodyne _ (anodyneExtensions_cylEnd X 0)
  refine (hc A).weakEquivalence_of_comp ?_
  rw [cylEnd_naturality]
  exact weakEquivalence_comp hA (hc L).weakEquivalence

end Cylinder

/-! ### Extensions into an injectively fibrant prestack -/

section Extension

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

variable {k : Type u} [CommRing k]

/-- A family of subcomplexes of a prestack, stable under algebra maps. -/
private structure Subprestack (E : Prestack k) where
  sub : ∀ B, (E.obj B).Subcomplex
  map_mem : ∀ {B C : SAlg k} (f : B ⟶ C) {m : SimplexCategoryᵒᵖ} (x : (E.obj B).obj m),
    x ∈ (sub B).obj m → (E.map f).app m x ∈ (sub C).obj m

/-- A family of subcomplexes stable under algebra maps, as a prestack. -/
private def Subprestack.toPrestack {E : Prestack k} (S : Subprestack E) : Prestack k where
  obj B := (S.sub B : SSet)
  map {B C} f := SSet.Subcomplex.lift ((S.sub B).ι ≫ E.map f) (by
    rintro m _ ⟨⟨x, hx⟩, rfl⟩
    exact S.map_mem f x hx)
  map_id B := by
    ext m x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_id B) m) x.1
  map_comp f g := by
    ext m x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_comp f g) m) x.1

/-- The inclusion of a family of subcomplexes. -/
private def Subprestack.ι {E : Prestack k} (S : Subprestack E) : S.toPrestack ⟶ E where
  app B := (S.sub B).ι
  naturality _ _ _ := rfl

private theorem prestack_naturality_apply {E F : Prestack k} (g : E ⟶ F) {B C : SAlg k} (f : B ⟶ C)
    {m : SimplexCategoryᵒᵖ} (x : (E.obj B).obj m) :
    (g.app C).app m ((E.map f).app m x) = (F.map f).app m ((g.app B).app m x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality f) m) x

/-- A map out of a family of subcomplexes commutes with the simplicial operators. -/
private theorem Subprestack.app_map {E F : Prestack k} (S : Subprestack E)
    (g : S.toPrestack ⟶ F) {B : SAlg k} {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m')
    {x : (E.obj B).obj m} (hx : x ∈ (S.sub B).obj m) :
    (g.app B).app m' ⟨(E.obj B).map a x, (S.sub B).map a hx⟩ =
      (F.obj B).map a ((g.app B).app m ⟨x, hx⟩) :=
  NatTrans.naturality_apply (g.app B) a (⟨x, hx⟩ : (S.toPrestack.obj B).obj m)

/-- A map out of a family of subcomplexes commutes with the algebra maps. -/
private theorem Subprestack.app_algMap {E F : Prestack k} (S : Subprestack E)
    (g : S.toPrestack ⟶ F) {B C : SAlg k} (f : B ⟶ C) {m : SimplexCategoryᵒᵖ} {x : (E.obj B).obj m}
    (hx : x ∈ (S.sub B).obj m) : (g.app C).app m ⟨(E.map f).app m x, S.map_mem f x hx⟩ =
      (F.map f).app m ((g.app B).app m ⟨x, hx⟩) :=
  prestack_naturality_apply g f (⟨x, hx⟩ : (S.toPrestack.obj B).obj m)

/-- Injective fibrancy, for a family of subcomplexes. -/
private theorem exists_extension {F : Prestack k} (hF : IsInjectivelyFibrant F) {E : Prestack k}
    (S : Subprestack E) (hS : ∀ B, WeakEquivalence (S.sub B).ι) (g : S.toPrestack ⟶ F) :
    ∃ g' : E ⟶ F, ∀ B m x (hx : x ∈ (S.sub B).obj m),
      (g'.app B).app m x = (g.app B).app m ⟨x, hx⟩ := by
  obtain ⟨g', h⟩ := hF S.toPrestack E S.ι
    (fun B ↦ ⟨(inferInstance : Mono (S.sub B).ι), hS B⟩) g
  refine ⟨g', fun B m x hx ↦ ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h B) m) ⟨x, hx⟩

/-- The cylinder on a prestack. -/
private def cylinder (E : Prestack k) : Prestack k := E ⋙ tensorRight Δ[1]

/-- The inclusion of the end `e` of the cylinder on a prestack. -/
private def cylinderEnd (E : Prestack k) (e : Fin 2) : E ⟶ cylinder E where
  app _ := cylEnd e
  naturality _ _ _ := rfl

/-- The map out of a family of subcomplexes with given values. -/
private def Subprestack.desc {E F : Prestack k} (S : Subprestack E)
    (g : ∀ B m (x : (E.obj B).obj m), x ∈ (S.sub B).obj m → (F.obj B).obj m)
    (h1 : ∀ B m m' (a : m ⟶ m') x hx, g B m' ((E.obj B).map a x) ((S.sub B).map a hx) =
      (F.obj B).map a (g B m x hx))
    (h2 : ∀ B C (f : B ⟶ C) m x hx, g C m ((E.map f).app m x) (S.map_mem f x hx) =
      (F.map f).app m (g B m x hx)) : S.toPrestack ⟶ F where
  app B :=
    { app m := ↾fun x ↦ g B m x.1 x.2
      naturality m m' a := by ext x; exact h1 B m m' a x.1 x.2 }
  naturality B C f := by ext m x; exact h2 B C f m x.1 x.2

/-- The homotopy extension property for injectively fibrant prestacks. -/
private theorem exists_homotopy_extension {F : Prestack k} (hF : IsInjectivelyFibrant F)
    {E : Prestack k} (S : Subprestack E) (g : E ⟶ F) (G : cylinder S.toPrestack ⟶ F)
    (h : ∀ B m x (hx : x ∈ (S.sub B).obj m),
      (G.app B).app m ((cylEnd 0).app m ⟨x, hx⟩) = (g.app B).app m x) :
    ∃ g' : E ⟶ F, ∀ B m x (hx : x ∈ (S.sub B).obj m),
      (g'.app B).app m x = (G.app B).app m ((cylEnd 1).app m ⟨x, hx⟩) := by
  classical
  let T : Subprestack (cylinder E) :=
    { sub B := (S.sub B).unionProd (SSet.horn.{u + 1} 1 0)
      map_mem {B C} f m x hx := by
        rw [SSet.Subcomplex.mem_unionProd_iff] at hx ⊢
        exact hx.imp id (S.map_mem f x.1) }
  have hT (B : SAlg k) (m) (x : (E.obj B).obj m) (t : (Δ[1] : SSet.{u + 1}).obj m)
      (hx : ((x, t) : ((cylinder E).obj B).obj m) ∈ (T.sub B).obj m) (hx' : x ∉ (S.sub B).obj m) :
      t = ((cylEnd 0).app m x).2 := by
    obtain h | h := (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · exact (mem_horn_one 0 t).1 h
    · exact absurd h hx'
  let q : T.toPrestack ⟶ F := T.desc
    (fun B m x _ ↦ if hx : x.1 ∈ (S.sub B).obj m then (G.app B).app m (⟨x.1, hx⟩, x.2)
      else (g.app B).app m x.1)
    (by
      rintro B m m' a ⟨x, t⟩ hxt
      change (if hx : (E.obj B).map a x ∈ (S.sub B).obj m' then
          (G.app B).app m' (⟨(E.obj B).map a x, hx⟩, (Δ[1] : SSet.{u + 1}).map a t)
        else (g.app B).app m' ((E.obj B).map a x)) = (F.obj B).map a
          (if hx : x ∈ (S.sub B).obj m then (G.app B).app m (⟨x, hx⟩, t) else (g.app B).app m x)
      by_cases hx : x ∈ (S.sub B).obj m
      · have hx' : (E.obj B).map a x ∈ (S.sub B).obj m' := (S.sub B).map a hx
        rw [dite_eq_left hx, dite_eq_left hx']
        exact NatTrans.naturality_apply (G.app B) a
          ((⟨x, hx⟩, t) : ((cylinder S.toPrestack).obj B).obj m)
      · rw [dite_eq_right hx, ← NatTrans.naturality_apply]
        split_ifs with hx'
        · rw [hT B m x t hxt hx]
          exact h B m' _ hx'
        · rfl)
    (by
      rintro B C f m ⟨x, t⟩ hxt
      change (if hx : (E.map f).app m x ∈ (S.sub C).obj m then
          (G.app C).app m (⟨(E.map f).app m x, hx⟩, t)
        else (g.app C).app m ((E.map f).app m x)) = (F.map f).app m
          (if hx : x ∈ (S.sub B).obj m then (G.app B).app m (⟨x, hx⟩, t) else (g.app B).app m x)
      by_cases hx : x ∈ (S.sub B).obj m
      · have hx' : (E.map f).app m x ∈ (S.sub C).obj m := S.map_mem f x hx
        rw [dite_eq_left hx, dite_eq_left hx']
        exact prestack_naturality_apply G f ((⟨x, hx⟩, t) : ((cylinder S.toPrestack).obj B).obj m)
      · rw [dite_eq_right hx]
        refine Eq.trans ?_ (prestack_naturality_apply g f x)
        split_ifs with hx'
        · rw [hT B m x t hxt hx]
          exact h C m _ hx'
        · rfl)
  obtain ⟨g', hg'⟩ := exists_extension hF T (fun B ↦ (isDeformationRetract_of_anodyne _
    (SSet.anodyneExtensions_unionProd_ι _ _ (SSet.anodyneExtensions.horn_ι _))).weakEquivalence) q
  exact ⟨cylinderEnd E 1 ≫ g', fun B m x hx ↦ (hg' B m ((cylEnd 1).app m x)
    ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx))).trans (dite_eq_left hx)⟩

/-- The inclusion of the image of a monomorphism is a weak equivalence if the monomorphism is. -/
private theorem weakEquivalence_range_ι {K L : SSet.{u + 1}} (i : K ⟶ L) [Mono i]
    (hi : WeakEquivalence i) : WeakEquivalence (SSet.Subcomplex.range i).ι := by
  refine (isDeformationRetract_of_anodyne (SSet.Subcomplex.toRange i)
    (.of_isIso _)).weakEquivalence_of_comp ?_
  rwa [SSet.Subcomplex.toRange_ι]

/-- Evaluation at the two ends of a path is naturally homotopic, for an injectively fibrant
prestack which preserves weak equivalences. -/
private theorem exists_path_homotopy {F : Prestack k} (hF : IsInjectivelyFibrant F)
    (hw : ∀ {B C : SAlg k} (f : B ⟶ C), AlgebraWeakEquivalence f → WeakEquivalence (F.map f)) :
    ∃ P : cylinder (pathFunctor k ⋙ F) ⟶ F, ∀ B e,
      cylEnd e ≫ P.app B = F.map ((pathEval k e).app B) := by
  let i (B : SAlg k) : F.obj B ⟶ F.obj ((pathFunctor k).obj B) := F.map ((pathConst k).app B)
  have hi (B : SAlg k) (e : Fin 2) : i B ≫ F.map ((pathEval k e).app B) = 𝟙 _ := by
    rw [← F.map_comp, pathConst_eval, F.map_id]
  let T : Subprestack (cylinder (pathFunctor k ⋙ F)) :=
    { sub B := (SSet.Subcomplex.range (i B)).unionProd (SSet.boundary.{u + 1} 1)
      map_mem {B C} f m x hx := by
        rw [SSet.Subcomplex.mem_unionProd_iff] at hx ⊢
        refine hx.imp id ?_
        rintro ⟨w, hw⟩
        refine ⟨(F.map f).app m w, ?_⟩
        have h1 : F.map f ≫ i C = i B ≫ F.map ((pathFunctor k).map f) := by
          rw [← F.map_comp, ← F.map_comp]
          exact congrArg F.map ((pathConst k).naturality f)
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) w).trans ?_
        exact congrArg ((F.map ((pathFunctor k).map f)).app m) hw }
  have (B : SAlg k) : Mono (i B) := mono_of_mono_fac (hi B 0)
  -- off the constant paths, a parameter is an end of the interval
  have key (B : SAlg k) (m m' : SimplexCategoryᵒᵖ) (a : m ⟶ m')
      (z : (F.obj ((pathFunctor k).obj B)).obj m) (t : (Δ[1] : SSet.{u + 1}).obj m)
      (h : ((z, t) : ((cylinder (pathFunctor k ⋙ F)).obj B).obj m) ∈ (T.sub B).obj m) :
      (F.map ((pathEval k (SSet.stdSimplex.asOrderHom
          ((Δ[1] : SSet.{u + 1}).map a t) 0)).app B)).app m z
        = (F.map ((pathEval k (SSet.stdSimplex.asOrderHom t 0)).app B)).app m z := by
    obtain h | ⟨w, rfl⟩ := (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h
    · obtain ⟨e, he⟩ := (mem_boundary_one t).1 h
      rw [(mem_horn_one e t).1 he]
      rfl
    · have h2 (e : Fin 2) : (F.map ((pathEval k e).app B)).app m ((i B).app m w) = w :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (hi B e) m) w
      exact (h2 _).trans (h2 _).symm
  let q : T.toPrestack ⟶ F := T.desc
    (fun B m x _ ↦ (F.map ((pathEval k (SSet.stdSimplex.asOrderHom x.2 0)).app B)).app m x.1)
    (by
      rintro B m m' a ⟨z, t⟩ h
      exact (NatTrans.naturality_apply (F.map ((pathEval k (SSet.stdSimplex.asOrderHom
        ((Δ[1] : SSet.{u + 1}).map a t) 0)).app B)) a z).trans
          (congrArg ((F.obj B).map a) (key B m m' a z t h)))
    (by
      rintro B C f m ⟨z, t⟩ h
      have h1 := congrArg F.map ((pathEval k (SSet.stdSimplex.asOrderHom t 0)).naturality f)
      rw [F.map_comp, F.map_comp] at h1
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) z)
  obtain ⟨P, hP⟩ := exists_extension hF T (fun B ↦ weakEquivalence_unionProd_boundary_ι _
    (weakEquivalence_range_ι (i B) (hw _ (pathConst_weakEquivalence B)))) q
  refine ⟨P, fun B e ↦ ?_⟩
  ext m z
  exact hP B m ((cylEnd e).app m z) ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inl ((mem_boundary_one _).2 ⟨e, (mem_horn_one e _).2 rfl⟩)))

end Extension

/-! ### Extension over a cell -/

section Cell

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open scoped Simplicial

variable {k : Type u} [CommRing k]

/-- The product of a set-valued functor with a simplicial set. -/
private def discreteProd (V : SAlg k ⥤ Type (u + 1)) (N : SSet.{u + 1}) : Prestack k :=
  V ⋙ (Functor.const SimplexCategoryᵒᵖ : Type (u + 1) ⥤ SSet.{u + 1}) ⋙ tensorRight N

/-- Extension over a cell: a set-valued functor with a deformation into a subfunctor, times a
simplicial set. -/
private theorem exists_cell_extension {F : Prestack k} (hF : IsInjectivelyFibrant F)
    (P : cylinder (pathFunctor k ⋙ F) ⟶ F)
    (hP : ∀ B e, cylEnd e ≫ P.app B = F.map ((pathEval k e).app B))
    (V : SAlg k ⥤ Type (u + 1)) (L : ∀ B, Set (V.obj B)) (D : V ⟶ pathFunctor k ⋙ V)
    (h1 : ∀ B v, V.map ((pathEval k 1).app B) (D.app B v) = v)
    (h0 : ∀ B v, V.map ((pathEval k 0).app B) (D.app B v) ∈ L B)
    (hD : ∀ B v, v ∈ L B → D.app B v ∈ L ((pathFunctor k).obj B))
    {N : SSet.{u + 1}} (M : N.Subcomplex) (S : Subprestack (discreteProd V N))
    (hS : ∀ B m (x : ((discreteProd V N).obj B).obj m),
      x ∈ (S.sub B).obj m ↔ x.1 ∈ L B ∨ x.2 ∈ M.obj m)
    (g : S.toPrestack ⟶ F) :
    ∃ g' : discreteProd V N ⟶ F, ∀ B m x (hx : x ∈ (S.sub B).obj m),
      (g'.app B).app m x = (g.app B).app m ⟨x, hx⟩ := by
  have m₀ (B : SAlg k) (m) (x : ((discreteProd V N).obj B).obj m) :
      ((V.map ((pathEval k 0).app B) (D.app B x.1), x.2) : ((discreteProd V N).obj B).obj m) ∈
        (S.sub B).obj m := (hS B m _).2 (Or.inl (h0 B x.1))
  let g0 : discreteProd V N ⟶ F :=
    { app B :=
        { app m := ↾fun x ↦ (g.app B).app m ⟨_, m₀ B m x⟩
          naturality m m' a := by ext x; exact S.app_map g a (m₀ B m x) }
      naturality B C f := by
        ext m x
        refine Eq.trans ?_ (S.app_algMap g f (m₀ B m x))
        have e1 : V.map ((pathEval k 0).app C) (D.app C (V.map f x.1)) =
            V.map f (V.map ((pathEval k 0).app B) (D.app B x.1)) := by
          have e2 := ConcreteCategory.congr_hom (D.naturality f) x.1
          have e3 := ConcreteCategory.congr_hom (congrArg V.map ((pathEval k 0).naturality f))
            (D.app B x.1)
          rw [V.map_comp, V.map_comp] at e3
          exact (congrArg _ e2).trans e3
        exact congrArg ((g.app C).app m) (Subtype.ext (Prod.ext e1 rfl)) }
  have m₁ (B : SAlg k) (m) (x : (S.toPrestack.obj B).obj m) :
      ((D.app B x.1.1, x.1.2) : ((discreteProd V N).obj ((pathFunctor k).obj B)).obj m) ∈
        (S.sub ((pathFunctor k).obj B)).obj m :=
    (hS _ m _).2 (((hS B m _).1 x.2).imp (hD B _) id)
  let c : S.toPrestack ⟶ pathFunctor k ⋙ F :=
    { app B :=
        { app m := ↾fun x ↦ (g.app ((pathFunctor k).obj B)).app m ⟨_, m₁ B m x⟩
          naturality m m' a := by ext x; exact S.app_map g a (m₁ B m x) }
      naturality B C f := by
        ext m x
        refine Eq.trans ?_ (S.app_algMap g ((pathFunctor k).map f) (m₁ B m x))
        have e2 := ConcreteCategory.congr_hom (D.naturality f) x.1.1
        exact congrArg ((g.app ((pathFunctor k).obj C)).app m) (Subtype.ext (Prod.ext e2 rfl)) }
  -- the value of the homotopy at the two ends
  have hc (B : SAlg k) (e : Fin 2) (m) (x : (S.toPrestack.obj B).obj m) :
      ((P.app B).app m ((cylEnd e).app m ((c.app B).app m x))) =
        (F.map ((pathEval k e).app B)).app m ((c.app B).app m x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hP B e) m) _
  obtain ⟨g', hg'⟩ := exists_homotopy_extension hF S g0
    (Functor.whiskerRight c (tensorRight Δ[1]) ≫ P) (fun B m x hx ↦ by
      refine (hc B 0 m ⟨x, hx⟩).trans ?_
      exact (prestack_naturality_apply g ((pathEval k 0).app B) _).symm)
  refine ⟨g', fun B m x hx ↦ ((hg' B m x hx).trans (hc B 1 m ⟨x, hx⟩)).trans ?_⟩
  refine (prestack_naturality_apply g ((pathEval k 1).app B) _).symm.trans ?_
  exact congrArg ((g.app B).app m) (Subtype.ext (Prod.ext (h1 B x.1) rfl))

end Cell

/-! ### Extension from one skeleton to the next -/

section Skeleton

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open scoped Simplicial

/-- The skeleton `X.skeleton m` consists of the images of the simplices of dimension less than `m`
under the simplicial operators. -/
private theorem mem_skeleton {X : SSet.{v}} {m : ℕ} {j : SimplexCategoryᵒᵖ} {x : X.obj j} :
    x ∈ (X.skeleton m).obj j ↔ ∃ i < m, ∃ (y : X _⦋i⦌) (a : op ⦋i⦌ ⟶ j), X.map a y = x := by
  constructor
  · intro h
    simp only [SSet.skeleton, OrderHom.coe_mk, Subfunctor.iSup_obj, Set.mem_iUnion] at h
    obtain ⟨i, y, a, rfl⟩ := h
    exact ⟨i, i.2, y.1, a, rfl⟩
  · rintro ⟨i, hi, y, a, rfl⟩
    exact (X.skeleton m).map a (X.mem_skeleton y hi)

private theorem app_mem_skeleton {X Y : SSet.{v}} (f : X ⟶ Y) {m : ℕ} {j : SimplexCategoryᵒᵖ}
    {x : X.obj j} (h : x ∈ (X.skeleton m).obj j) : f.app j x ∈ (Y.skeleton m).obj j := by
  obtain ⟨i, hi, y, a, rfl⟩ := mem_skeleton.1 h
  exact mem_skeleton.2 ⟨i, hi, f.app _ y, a, (NatTrans.naturality_apply f a y).symm⟩

private theorem map_mem_skeleton_of_degenerate {X : SSet.{v}} {m : ℕ} {x : X _⦋m⦌}
    (h : x ∈ X.degenerate m) {j : SimplexCategoryᵒᵖ} (a : op ⦋m⦌ ⟶ j) :
    X.map a x ∈ (X.skeleton m).obj j := by
  obtain ⟨i, hi, f, y, rfl⟩ := h
  exact (X.skeleton m).map a (mem_skeleton.2 ⟨i, hi, y, f.op, rfl⟩)

/-- A nondegenerate simplex, degenerated along a surjection, is not in a lower skeleton. -/
private theorem map_notMem_skeleton {X : SSet.{v}} {m : ℕ} {x : X _⦋m⦌} (h : x ∉ X.degenerate m)
    {j : SimplexCategoryᵒᵖ} (a : op ⦋m⦌ ⟶ j) [Epi a.unop] : X.map a x ∉ (X.skeleton m).obj j := by
  intro hx
  obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi a.unop
  have h₁ : X.map s.section_.op (X.map a x) = x := by
    have h₂ : a ≫ s.section_.op = 𝟙 _ := Quiver.Hom.unop_inj s.id
    refine (ConcreteCategory.congr_hom (X.map_comp a s.section_.op) x).symm.trans ?_
    rw [h₂, X.map_id]
    rfl
  have h₃ : x ∈ (X.skeleton m).obj _ := h₁ ▸ (X.skeleton m).map s.section_.op hx
  exact lt_irrefl _ ((X.mem_skeleton_obj_iff_of_nonDegenerate ⟨x, h⟩ m).1 h₃)

/-- The representation of a simplex as a degeneration of a nondegenerate one is unique. -/
private theorem unique_representation {X : SSet.{v}} {m : ℕ} {x x' : X _⦋m⦌}
    (h : x ∉ X.degenerate m) (h' : x' ∉ X.degenerate m) {j : SimplexCategoryᵒᵖ}
    (a a' : op ⦋m⦌ ⟶ j) [Epi a.unop]
    (e : X.map a x = X.map a' x') : x = x' ∧ a = a' := by
  induction j using Opposite.rec with | _ j => ?_
  induction j using SimplexCategory.rec with | _ j => ?_
  have h1 := X.unique_nonDegenerate_simplex _ a.unop ⟨x, h⟩ rfl a'.unop ⟨x', h'⟩ e
  have h2 := X.unique_nonDegenerate_map _ a.unop ⟨x, h⟩ rfl a'.unop ⟨x', h'⟩ e
  exact ⟨congrArg Subtype.val h1, Quiver.Hom.unop_inj h2⟩

variable {k : Type u} [CommRing k]

/-- The set-valued functor of `m`-simplices of a prestack. -/
private def level (G : Prestack k) (m : ℕ) : SAlg k ⥤ Type (u + 1) :=
  G ⋙ (evaluation _ _).obj (op ⦋m⦌)

/-- A deformation of each positive level of a prestack into the degenerate simplices. -/
private structure Deformation (G : Prestack k) where
  map (m : ℕ) : level G (m + 1) ⟶ pathFunctor k ⋙ level G (m + 1)
  eval_one (m : ℕ) (B : SAlg k) (x : (G.obj B) _⦋m + 1⦌) :
    (G.map ((pathEval k 1).app B)).app _ ((map m).app B x) = x
  eval_zero (m : ℕ) (B : SAlg k) (x : (G.obj B) _⦋m + 1⦌) :
    (G.map ((pathEval k 0).app B)).app _ ((map m).app B x) ∈ (G.obj B).degenerate (m + 1)
  degenerate (m : ℕ) (B : SAlg k) (x : (G.obj B) _⦋m + 1⦌) (hx : x ∈ (G.obj B).degenerate (m + 1)) :
    (map m).app B x ∈ (G.obj ((pathFunctor k).obj B)).degenerate (m + 1)

/-- The part of a product with a simplicial set over a skeleton or over a subcomplex. -/
private def stage (G : Prestack k) {N : SSet.{u + 1}} (M : N.Subcomplex) (m : ℕ) :
    Subprestack (G ⋙ tensorRight N) where
  sub B := ((G.obj B).skeleton m).unionProd M
  map_mem f _ _ hx := (SSet.Subcomplex.mem_unionProd_iff _ _ _).2
    (((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id (app_mem_skeleton (G.map f)))

private theorem mem_stage {G : Prestack k} {N : SSet.{u + 1}} {M : N.Subcomplex} {m : ℕ}
    {B : SAlg k} {j : SimplexCategoryᵒᵖ} {x : ((G ⋙ tensorRight N).obj B).obj j} :
    x ∈ ((stage G M m).sub B).obj j ↔ x.2 ∈ M.obj j ∨ x.1 ∈ ((G.obj B).skeleton m).obj j :=
  SSet.Subcomplex.mem_unionProd_iff _ _ _

/-- A simplex of the standard simplex, as a simplicial operator. -/
private abbrev operator {m : ℕ} {j : SimplexCategoryᵒᵖ} (a : (Δ[m] : SSet.{v}).obj j) :
    op ⦋m⦌ ⟶ j :=
  (SSet.stdSimplex.objEquiv a).op

private theorem operator_map {m : ℕ} {j j' : SimplexCategoryᵒᵖ} (b : j ⟶ j')
    (a : (Δ[m] : SSet.{v}).obj j) : operator ((Δ[m] : SSet.{v}).map b a) = operator a ≫ b := rfl

/-- A simplex of a stage which is not in the previous stage comes from a top-dimensional cell. -/
private theorem exists_operator_of_notMem_stage {G : Prestack k} {N : SSet.{u + 1}}
    {M : N.Subcomplex} {m : ℕ} {B : SAlg k} {j : SimplexCategoryᵒᵖ}
    {x : ((G ⋙ tensorRight N).obj B).obj j}
    (hx : x ∈ ((stage G M (m + 1)).sub B).obj j) (h : x ∉ ((stage G M m).sub B).obj j) :
    ∃ (y : (G.obj B) _⦋m⦌) (a : (Δ[m] : SSet.{u + 1}).obj j),
      (G.obj B).map (operator a) y = x.1 := by
  obtain ⟨h₁, h₂⟩ := not_or.1 (mt mem_stage.2 h)
  obtain ⟨i, hi, y, a, hy⟩ := mem_skeleton.1 ((mem_stage.1 hx).resolve_left h₁)
  obtain rfl : i = m := by
    by_contra hne
    exact h₂ (mem_skeleton.2 ⟨i, by omega, y, a, hy⟩)
  exact ⟨y, SSet.stdSimplex.objEquiv.symm a.unop, hy⟩

/-- Extension from one skeleton to the next. -/
private theorem exists_stage_extension {F : Prestack k} (hF : IsInjectivelyFibrant F)
    (P : cylinder (pathFunctor k ⋙ F) ⟶ F)
    (hP : ∀ B e, cylEnd e ≫ P.app B = F.map ((pathEval k e).app B))
    {G : Prestack k} (D : Deformation G) {N : SSet.{u + 1}} (M : N.Subcomplex) (m : ℕ)
    (g : (stage G M (m + 1)).toPrestack ⟶ F) :
    ∃ g' : (stage G M (m + 2)).toPrestack ⟶ F, ∀ B j x (hx : x ∈ ((stage G M (m + 1)).sub B).obj j)
      (hx' : x ∈ ((stage G M (m + 2)).sub B).obj j),
        (g'.app B).app j ⟨x, hx'⟩ = (g.app B).app j ⟨x, hx⟩ := by
  classical
  -- the cells of dimension `m + 1`, and their part over which the given map is defined
  let N' : SSet.{u + 1} := Δ[m + 1] ⊗ N
  let M' : N'.Subcomplex := (∂Δ[m + 1]).unionProd M
  let C := discreteProd (level G (m + 1)) N'
  let S : Subprestack C :=
    { sub B :=
        { obj j := {x | x.1 ∈ (G.obj B).degenerate (m + 1) ∨ x.2 ∈ M'.obj j}
          map a _ hx := hx.imp id (fun h ↦ M'.map a h) }
      map_mem f _ _ hx := hx.imp (fun h ↦ SSet.degenerate_app_apply h (G.map f)) id }
  have mem {B : SAlg k} {j} {x : (C.obj B).obj j} (hx : x ∈ (S.sub B).obj j) :
      (((G.obj B).map (operator x.2.1) x.1, x.2.2) : ((G ⋙ tensorRight N).obj B).obj j) ∈
        ((stage G M (m + 1)).sub B).obj j := by
    obtain h | h := hx
    · exact mem_stage.2 (Or.inr (map_mem_skeleton_of_degenerate h _))
    · obtain h | h := (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h
      · exact mem_stage.2 (Or.inl h)
      · obtain ⟨i, a, ha⟩ := SimplexCategory.eq_comp_δ_of_not_surjective
          (SSet.stdSimplex.objEquiv x.2.1) h
        refine mem_stage.2 (Or.inr (mem_skeleton.2
          ⟨m, Nat.lt_succ_self m, (G.obj B).map (SimplexCategory.δ i).op x.1, a.op, ?_⟩))
        refine (ConcreteCategory.congr_hom
          ((G.obj B).map_comp (SimplexCategory.δ i).op a.op) x.1).symm.trans ?_
        rw [← op_comp, ← ha]
  -- a simplex over which the given map is not defined is nondegenerate and surjective
  have nondeg {B : SAlg k} {j} {x : (C.obj B).obj j} (hx : x ∉ (S.sub B).obj j) :
      x.1 ∉ (G.obj B).degenerate (m + 1) ∧ x.2.2 ∉ M.obj j ∧ Epi (operator x.2.1).unop := by
    obtain ⟨h₁, h₂⟩ := not_or.1 hx
    obtain ⟨h₃, h₄⟩ := not_or.1 (mt (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 h₂)
    exact ⟨h₁, h₃, SimplexCategory.epi_iff_surjective.2 (not_not.1 h₄)⟩
  let c : S.toPrestack ⟶ F := S.desc (fun B j x hx ↦ (g.app B).app j ⟨_, mem hx⟩)
    (by
      intro B j j' a x hx
      refine Eq.trans ?_ ((stage G M (m + 1)).app_map g a (mem hx))
      refine congrArg ((g.app B).app j') (Subtype.ext (Prod.ext ?_ rfl))
      exact ConcreteCategory.congr_hom ((G.obj B).map_comp (operator x.2.1) a) x.1)
    (by
      intro B B' f j x hx
      refine Eq.trans ?_ ((stage G M (m + 1)).app_algMap g f (mem hx))
      refine congrArg ((g.app B').app j) (Subtype.ext (Prod.ext ?_ rfl))
      exact (NatTrans.naturality_apply (G.map f) (operator x.2.1) x.1).symm)
  obtain ⟨e, he⟩ := exists_cell_extension hF P hP (level G (m + 1))
    (fun B ↦ (G.obj B).degenerate (m + 1)) (D.map m) (D.eval_one m) (D.eval_zero m)
    (D.degenerate m) M' S (fun _ _ _ ↦ Iff.rfl) c
  -- each simplex of the next stage has a value compatible with both maps
  have ex (B : SAlg k) (j) (x : ((G ⋙ tensorRight N).obj B).obj j)
      (hx : x ∈ ((stage G M (m + 2)).sub B).obj j) : ∃ v : (F.obj B).obj j,
      (∀ h : x ∈ ((stage G M (m + 1)).sub B).obj j, v = (g.app B).app j ⟨x, h⟩) ∧
      ∀ (y : (G.obj B) _⦋m + 1⦌) (a : (Δ[m + 1] : SSet.{u + 1}).obj j),
        (G.obj B).map (operator a) y = x.1 → v = (e.app B).app j (y, a, x.2) := by
    obtain ⟨x, z⟩ := x
    by_cases h : ((x, z) : ((G ⋙ tensorRight N).obj B).obj j) ∈ ((stage G M (m + 1)).sub B).obj j
    · refine ⟨(g.app B).app j ⟨_, h⟩, fun _ ↦ rfl, ?_⟩
      rintro y a rfl
      by_cases hc : ((y, a, z) : (C.obj B).obj j) ∈ (S.sub B).obj j
      · exact (he B j (y, a, z) hc).symm
      · obtain ⟨h₁, h₂, h₃⟩ := nondeg hc
        exact ((mem_stage.1 h).elim h₂ (map_notMem_skeleton h₁ (operator a))).elim
    · have hn {y : (G.obj B) _⦋m + 1⦌} {a : (Δ[m + 1] : SSet.{u + 1}).obj j}
          (hy : (G.obj B).map (operator a) y = x) :
          y ∉ (G.obj B).degenerate (m + 1) ∧ z ∉ M.obj j ∧ Epi (operator a).unop := by
        subst hy
        exact nondeg (x := ((y, a, z) : (C.obj B).obj j)) (mt mem h)
      obtain ⟨y, a, hy⟩ := exists_operator_of_notMem_stage hx h
      refine ⟨(e.app B).app j (y, a, z), fun h' ↦ absurd h' h, fun y' a' hy' ↦ ?_⟩
      obtain ⟨h₁, -, h₂⟩ := hn hy
      obtain ⟨rfl, h₃⟩ := unique_representation h₁ (hn hy').1 (operator a) (operator a')
        (hy.trans hy'.symm)
      rw [SSet.stdSimplex.objEquiv.injective (Quiver.Hom.op_inj h₃)]
  choose val hval₁ hval₂ using ex
  refine ⟨Subprestack.desc _ val (fun B j j' b x hx ↦ ?_) (fun B B' f j x hx ↦ ?_),
    fun B j x hx hx' ↦ hval₁ B j x hx' hx⟩
  · by_cases h : x ∈ ((stage G M (m + 1)).sub B).obj j
    · rw [hval₁ B j x hx h, hval₁ B j' _ _ (((stage G M (m + 1)).sub B).map b h)]
      exact (stage G M (m + 1)).app_map g b h
    · obtain ⟨y, a, hy⟩ := exists_operator_of_notMem_stage hx h
      rw [hval₂ B j x hx y a hy, hval₂ B j' _ _ y ((Δ[m + 1] : SSet.{u + 1}).map b a) ?_]
      · exact NatTrans.naturality_apply (e.app B) b ((y, a, x.2) : (C.obj B).obj j)
      · rw [operator_map, (G.obj B).map_comp]
        exact congrArg ((G.obj B).map b) hy
  · by_cases h : x ∈ ((stage G M (m + 1)).sub B).obj j
    · rw [hval₁ B j x hx h, hval₁ B' j _ _ ((stage G M (m + 1)).map_mem f x h)]
      exact (stage G M (m + 1)).app_algMap g f h
    · obtain ⟨y, a, hy⟩ := exists_operator_of_notMem_stage hx h
      rw [hval₂ B j x hx y a hy, hval₂ B' j _ _ ((G.map f).app _ y) a ?_]
      · exact prestack_naturality_apply e f ((y, a, x.2) : (C.obj B).obj j)
      · exact (NatTrans.naturality_apply (G.map f) (operator a) y).symm.trans
          (congrArg ((G.map f).app j) hy)

end Skeleton

/-! ### Extension from the zero skeleton -/

section Total

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open scoped Simplicial

variable {k : Type u} [CommRing k]

/-- Extension from the zero skeleton to the whole prestack. -/
private theorem exists_total_extension {F : Prestack k} (hF : IsInjectivelyFibrant F)
    (P : cylinder (pathFunctor k ⋙ F) ⟶ F)
    (hP : ∀ B e, cylEnd e ≫ P.app B = F.map ((pathEval k e).app B))
    {G : Prestack k} (D : Deformation G) {N : SSet.{u + 1}} (M : N.Subcomplex)
    (g : (stage G M 1).toPrestack ⟶ F) :
    ∃ g' : G ⋙ tensorRight N ⟶ F, ∀ B j x (hx : x ∈ ((stage G M 1).sub B).obj j),
      (g'.app B).app j x = (g.app B).app j ⟨x, hx⟩ := by
  choose next hnext using exists_stage_extension hF P hP D M
  let s : ∀ m, (stage G M (m + 1)).toPrestack ⟶ F := fun m ↦ Nat.rec g next m
  have hs (m : ℕ) (B) (j) (x) (hx : x ∈ ((stage G M (m + 1)).sub B).obj j)
      (hx' : x ∈ ((stage G M (m + 2)).sub B).obj j) :
      ((s (m + 1)).app B).app j ⟨x, hx'⟩ = ((s m).app B).app j ⟨x, hx⟩ := hnext m (s m) B j x hx hx'
  have up {m n : ℕ} (hmn : m ≤ n) {B : SAlg k} {j} {x : ((G ⋙ tensorRight N).obj B).obj j}
      (hx : x ∈ ((stage G M (m + 1)).sub B).obj j) : x ∈ ((stage G M (n + 1)).sub B).obj j :=
    mem_stage.2 ((mem_stage.1 hx).imp id
      fun h ↦ (G.obj B).skeleton.monotone (Nat.succ_le_succ hmn) j h)
  have hs' {m n : ℕ} (hmn : m ≤ n) (B) (j) (x) (hx : x ∈ ((stage G M (m + 1)).sub B).obj j) :
      ((s n).app B).app j ⟨x, up hmn hx⟩ = ((s m).app B).app j ⟨x, hx⟩ := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact (hs n B j x (up hmn hx) _).trans ih
  have hs'' {m n : ℕ} (B) (j) (x) (hx : x ∈ ((stage G M (m + 1)).sub B).obj j)
      (hx' : x ∈ ((stage G M (n + 1)).sub B).obj j) :
      ((s m).app B).app j ⟨x, hx⟩ = ((s n).app B).app j ⟨x, hx'⟩ := by
    obtain h | h := le_total m n
    · exact (hs' h B j x hx).symm
    · exact hs' h B j x hx'
  have all (B : SAlg k) (j : SimplexCategoryᵒᵖ) (x : ((G ⋙ tensorRight N).obj B).obj j) :
      x ∈ ((stage G M (j.unop.len + 1)).sub B).obj j :=
    mem_stage.2 (Or.inr (mem_skeleton.2 ⟨j.unop.len, Nat.lt_succ_self _, x.1, 𝟙 _, by
      rw [(G.obj B).map_id]; rfl⟩))
  refine ⟨{
    app B :=
      { app j := ↾fun x ↦ ((s j.unop.len).app B).app j ⟨x, all B j x⟩
        naturality j j' a := by
          ext x
          exact (hs'' B j' _ _ _).trans
            ((stage G M (j.unop.len + 1)).app_map (s j.unop.len) a (all B j x)) }
    naturality B C f := by
      ext j x
      exact (stage G M (j.unop.len + 1)).app_algMap (s j.unop.len) f (all B j x) },
    fun B j x hx ↦ hs'' (n := 0) B j x _ hx⟩

end Total

/-! ### A deformation of the affine mapping prestack -/

section Affine

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open scoped Simplicial

/-- Bound an operator by `e` where the path parameter vanishes. -/
private def cut {m : ℕ} (e : Fin (m + 1)) {d : SimplexCategoryᵒᵖ} (b : op ⦋m⦌ ⟶ d)
    (t : d.unop ⟶ ⦋1⦌) : op ⦋m⦌ ⟶ d :=
  Quiver.Hom.op (X := d.unop) (Y := ⦋m⦌) (SimplexCategory.Hom.mk
    ⟨fun i ↦ if t.toOrderHom i = 0 then min (b.unop.toOrderHom i) e else b.unop.toOrderHom i,
      fun i j hij ↦ by
        have h1 := b.unop.toOrderHom.monotone hij
        have h2 := t.toOrderHom.monotone hij
        dsimp only
        by_cases h : t.toOrderHom j = 0
        · have h' : t.toOrderHom i = 0 := le_antisymm (h2.trans_eq h) (Fin.zero_le _)
          rw [ite_eq_left h, ite_eq_left h']
          exact min_le_min_right _ h1
        · rw [ite_eq_right h]
          split_ifs
          · exact (min_le_left _ _).trans h1
          · exact h1⟩)

private theorem op_ext {m : ℕ} {d : SimplexCategoryᵒᵖ} {a b : op ⦋m⦌ ⟶ d}
    (h : ∀ i, a.unop.toOrderHom i = b.unop.toOrderHom i) : a = b :=
  Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

private theorem cut_apply {m : ℕ} (e : Fin (m + 1)) {d : SimplexCategoryᵒᵖ} (b : op ⦋m⦌ ⟶ d)
    (t : d.unop ⟶ ⦋1⦌) (i) : (cut e b t).unop.toOrderHom i =
      if t.toOrderHom i = 0 then min (b.unop.toOrderHom i) e else b.unop.toOrderHom i := rfl

private theorem cut_comp {m : ℕ} (e : Fin (m + 1)) {d d' : SimplexCategoryᵒᵖ} (b : op ⦋m⦌ ⟶ d)
    (t : d.unop ⟶ ⦋1⦌) (f : d ⟶ d') : cut e b t ≫ f = cut e (b ≫ f) (f.unop ≫ t) := rfl

private theorem cut_one {m : ℕ} (e : Fin (m + 1)) {d : SimplexCategoryᵒᵖ} (b : op ⦋m⦌ ⟶ d) :
    cut e b (intervalPt _ 1) = b :=
  op_ext fun i ↦ (cut_apply e b _ i).trans (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))

private theorem comp_cut {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (e : Fin (m + 1)) {d : SimplexCategoryᵒᵖ}
    (b : op ⦋m⦌ ⟶ d) (t : d.unop ⟶ ⦋1⦌) :
    f.op ≫ cut e b t = cut (f.toOrderHom e) (f.op ≫ b) t := op_ext fun i ↦ by
  rw [cut_apply]
  change f.toOrderHom ((cut e b t).unop.toOrderHom i) =
    ite _ (min (f.toOrderHom _) _) (f.toOrderHom _)
  rw [cut_apply, ← f.toOrderHom.monotone.map_min]
  split_ifs <;> rfl

/-- The operator bounding all values by `e`. -/
private def cutHom {m : ℕ} (e : Fin (m + 1)) : ⦋m⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ min i e, fun _ _ h ↦ min_le_min_right _ h⟩

private theorem cut_zero {m : ℕ} (e : Fin (m + 1)) {d : SimplexCategoryᵒᵖ} (b : op ⦋m⦌ ⟶ d) :
    cut e b (intervalPt _ 0) = (cutHom e).op ≫ b :=
  op_ext fun i ↦ (cut_apply e b _ i).trans (ite_eq_left (rfl : (0 : Fin 2) = 0))

variable {k : Type u} [CommRing k]

/-- The deformation of a mapping simplex by `cut`, with values in the path algebra. -/
private def deform {m : ℕ} (e : Fin (m + 1)) {R B : SAlg k}
    (a : Functor.HomObj R B (coyoneda.obj (op (op ⦋m⦌)))) :
    Functor.HomObj R (pathAlg B) (coyoneda.obj (op (op ⦋m⦌))) where
  app c b := pathLift (fun d f t ↦ R.map f ≫ a.app d (cut e (b ≫ f) t)) fun {d d'} g f t ↦ by
    have h := a.naturality g (cut e (b ≫ f) t)
    rw [Category.assoc, ← h, ← Category.assoc, ← R.map_comp]
    change _ ≫ a.app d' (cut e (b ≫ f) t ≫ g) = _
    rw [cut_comp, Category.assoc]
  naturality {c d} g b := pathObj_hom_ext fun d' f t ↦ by
    rw [Category.assoc, pathLift_pr]
    change _ = _ ≫ (pathAlg B).map g ≫ pathPr B d d' f t
    rw [pathAlg_map_pr, pathLift_pr, ← Category.assoc, ← R.map_comp]
    change _ ≫ a.app d' (cut e ((b ≫ g) ≫ f) t) = _
    rw [Category.assoc]

private theorem deform_pr {m : ℕ} (e : Fin (m + 1)) {R B : SAlg k}
    (a : Functor.HomObj R B (coyoneda.obj (op (op ⦋m⦌)))) (c : SimplexCategoryᵒᵖ) (b : op ⦋m⦌ ⟶ c)
    (d : SimplexCategoryᵒᵖ) (f : c ⟶ d) (t : d.unop ⟶ ⦋1⦌) :
    (deform e a).app c b ≫ pathPr B c d f t = R.map f ≫ a.app d (cut e (b ≫ f) t) := rfl

/-- The affine mapping prestack deforms in each positive dimension into its degenerate part. -/
private def affineDeformation (Q : AlgebraReplacementFunctor k) (A : SAlg k) :
    Deformation (affineMapping k Q A) :=
  let R := Q.functor.obj A
  {
  map m :=
    { app B := ↾fun x ↦ ULift.up (deform (Fin.last m).castSucc x.down)
      naturality B C f := by
        ext x
        apply ULift.ext
        apply Functor.HomObj.ext
        funext c b
        apply pathObj_hom_ext
        intro d g t
        exact (Category.assoc (R.map g) (x.down.app d (cut _ (b ≫ g) t)) (f.app d)).symm }
  eval_one m B x := by
    apply ULift.ext
    apply Functor.HomObj.ext
    funext c b
    change (deform _ x.down).app c b ≫ pathPr B c c (𝟙 c) (intervalPt _ 1) = x.down.app c b
    rw [deform_pr, Category.comp_id, cut_one, R.map_id, Category.id_comp]
  eval_zero m B x := by
    have h : ¬ Function.Surjective (cutHom (Fin.last m).castSucc).toOrderHom := fun h ↦ by
      obtain ⟨i, hi⟩ := h (Fin.last (m + 1))
      have h1 : (cutHom (Fin.last m).castSucc).toOrderHom i ≤ (Fin.last m).castSucc :=
        min_le_right _ _
      rw [hi] at h1
      exact absurd h1 (not_le.2 (Fin.castSucc_lt_last _))
    obtain ⟨i, f, hf⟩ := SimplexCategory.eq_comp_δ_of_not_surjective _ h
    refine ⟨m, Nat.lt_succ_self m, f,
      ((affineMapping k Q A).obj B).map (SimplexCategory.δ i).op x, ?_⟩
    refine (ConcreteCategory.congr_hom
      (((affineMapping k Q A).obj B).map_comp (SimplexCategory.δ i).op f.op) x).symm.trans ?_
    rw [← op_comp, ← hf]
    apply ULift.ext
    apply Functor.HomObj.ext
    funext c b
    change x.down.app c ((cutHom _).op ≫ b) =
      (deform _ x.down).app c b ≫ pathPr B c c (𝟙 c) (intervalPt _ 0)
    rw [deform_pr, Category.comp_id, cut_zero, R.map_id, Category.id_comp]
  degenerate m B x hx := by
    obtain ⟨i, hi, f, y, rfl⟩ := hx
    refine ⟨i, hi, f, ULift.up (deform (f.toOrderHom (Fin.last m).castSucc) y.down), ?_⟩
    apply ULift.ext
    apply Functor.HomObj.ext
    funext c b
    apply pathObj_hom_ext
    intro d g t
    change (deform _ y.down).app c (f.op ≫ b) ≫ _ = R.map g ≫ y.down.app d (f.op ≫ cut _ (b ≫ g) t)
    rw [deform_pr, comp_cut, Category.assoc] }

end Affine

/-! ### Evaluation at the identity -/

section Evaluation

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

/-- A trivial Kan fibration is a weak equivalence. -/
private theorem weakEquivalence_of_rlp {S T : SSet.{v}} (p : S ⟶ T)
    (hp : SSet.modelCategoryQuillen.I.rlp p) : WeakEquivalence p := by
  rw [← SSet.rlp_monomorphisms] at hp
  have h1 := hp (⊥ : T.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq1 : CommSq (SSet.Subcomplex.isInitialBot.to S) (⊥ : T.Subcomplex).ι p (𝟙 T) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := sq1.lift
  have hs : s ≫ p = 𝟙 T := sq1.fac_right
  have : Mono (S ◁ (SSet.boundary.{v} 1).ι) := ⟨fun f g h ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · simpa using congrArg (· ≫ CartesianMonoidalCategory.fst _ _) h
    · rw [← cancel_mono (SSet.boundary.{v} 1).ι]
      simpa using congrArg (· ≫ CartesianMonoidalCategory.snd _ _) h⟩
  have h2 := hp (S ◁ (SSet.boundary.{v} 1).ι) (MorphismProperty.monomorphisms.infer_property _)
  have sq2 : CommSq (boundaryDesc ![p ≫ s, 𝟙 S]) (S ◁ (SSet.boundary.{v} 1).ι) p
      (CartesianMonoidalCategory.fst S Δ[1] ≫ p) := ⟨boundary_hom_ext fun e ↦ by
    rw [← Category.assoc, boundaryEnd_boundaryDesc]
    change _ = p
    revert e
    rw [Fin.forall_fin_two]
    exact ⟨by change (p ≫ s) ≫ p = p; rw [Category.assoc, hs, Category.comp_id],
      Category.id_comp p⟩⟩
  have hH (e : Fin 2) : cylEnd e ≫ sq2.lift = ![p ≫ s, 𝟙 S] e := by
    rw [← boundaryEnd_whiskerLeft, Category.assoc, sq2.fac_left, boundaryEnd_boundaryDesc]
  exact (weakEquivalence_of_inverse p s hs sq2.lift (hH 0) (hH 1)).1

variable {k : Type u} [CommRing k]

section Evaluation

variable (Q : AlgebraReplacementFunctor k) (F : Prestack k) (A : SAlg k)

/-- The constant simplex at an algebra map. -/
private def constSimplex {B : SAlg k} (f : Q.functor.obj A ⟶ B) (j : SimplexCategoryᵒᵖ) :
    ((affineMapping k Q A).obj B).obj j := ULift.up (Functor.HomObj.ofNatTrans f)

/-- Evaluation of the affine mapping space at the identity of the replacement `Q A`. -/
private def evaluationAtId : affineParameters Q F A ⟶ F.obj (Q.functor.obj A) where
  app n := ↾fun a ↦ ((a.app n (𝟙 n)).app (Q.functor.obj A)) (constSimplex Q A (𝟙 _) n)
  naturality n m f := by
    ext a
    exact congrArg (fun t ↦ (t.app (Q.functor.obj A)) (constSimplex Q A (𝟙 _) n))
      (a.naturality f (𝟙 n))

/-- Evaluation at the augmentation is evaluation at the identity followed by the map induced by the
augmentation. -/
private theorem evaluationAtId_comp :
    evaluationAtId Q F A ≫ F.map (Q.augmentation.app A) = parameterPoint Q F A := by
  ext n a
  exact (congrArg (fun t ↦ t (constSimplex Q A (𝟙 _) n))
    ((a.app n (𝟙 n)).naturality (Q.augmentation.app A))).symm

private theorem constSimplex_injective {B : SAlg k} {j : SimplexCategoryᵒᵖ}
    {f g : Q.functor.obj A ⟶ B} (h : constSimplex Q A f j = constSimplex Q A g j) : f = g := by
  refine NatTrans.ext (funext fun c ↦ ?_)
  exact congrArg (fun x : ((affineMapping k Q A).obj B).obj j ↦
    x.down.app c (Quiver.Hom.op (SimplexCategory.const c.unop j.unop 0))) h

private theorem constSimplex_mem_skeleton {B : SAlg k} (f : Q.functor.obj A ⟶ B)
    (j : SimplexCategoryᵒᵖ) :
    constSimplex Q A f j ∈ (((affineMapping k Q A).obj B).skeleton 1).obj j :=
  mem_skeleton.2 ⟨0, Nat.one_pos, constSimplex Q A f _,
    (SimplexCategory.isTerminalZero.from j.unop).op, rfl⟩

/-- The simplices of the zero skeleton of the affine mapping space are constant. -/
private theorem exists_constSimplex {B : SAlg k} {j : SimplexCategoryᵒᵖ}
    {x : ((affineMapping k Q A).obj B).obj j}
    (h : x ∈ (((affineMapping k Q A).obj B).skeleton 1).obj j) :
    ∃ f, x = constSimplex Q A f j := by
  obtain ⟨i, hi, y, a, rfl⟩ := mem_skeleton.1 h
  obtain rfl : i = 0 := by omega
  have uniq {c : SimplexCategoryᵒᵖ} (b b' : op ⦋0⦌ ⟶ c) : b = b' :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  let t (c : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ c := (SimplexCategory.isTerminalZero.from c.unop).op
  refine ⟨{ app c := y.down.app c (t c)
            naturality c d f := ?_ }, ?_⟩
  · rw [uniq (t d) (t c ≫ f)]
    exact y.down.naturality f (t c)
  · apply ULift.ext
    apply Functor.HomObj.ext
    funext c b
    exact congrArg (y.down.app c) (uniq _ _)

/-- Evaluation of the affine mapping space at the identity is a trivial Kan fibration. -/
private theorem rlp_evaluationAtId (hF : IsInjectivelyFibrant F)
    (hw : ∀ {B C : SAlg k} (f : B ⟶ C), AlgebraWeakEquivalence f → WeakEquivalence (F.map f)) :
    SSet.modelCategoryQuillen.I.rlp (evaluationAtId Q F A) := by
  classical
  obtain ⟨P, hP⟩ := exists_path_homotopy hF hw
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {w v} sq ↦ ?_⟩
  let R := Q.functor.obj A
  let G := affineMapping k Q A
  -- the value prescribed on a simplex over the boundary
  let bd (B : SAlg k) (j) (x : (G.obj B).obj j) (y : (∂Δ[n] : SSet.{u + 1}).obj j) :
      (F.obj B).obj j := ((w.app j y).app j (𝟙 j)).app B x
  have hbd (B : SAlg k) (j) (f : R ⟶ B) (y : (Δ[n] : SSet.{u + 1}).obj j)
      (hy : y ∈ ∂Δ[n].obj j) :
      bd B j (constSimplex Q A f j) ⟨y, hy⟩ = (F.map f).app j (v.app j y) := by
    have h1 := congrArg (fun t ↦ t (constSimplex Q A (𝟙 _) j))
      (((w.app j ⟨y, hy⟩).app j (𝟙 j)).naturality f)
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w j) ⟨y, hy⟩
    exact h1.trans (congrArg ((F.map f).app j) h2)
  have ex (B : SAlg k) (j) (x : ((G ⋙ tensorRight Δ[n]).obj B).obj j)
      (hx : x ∈ ((stage G ∂Δ[n] 1).sub B).obj j) : ∃ z : (F.obj B).obj j,
      (∀ h : x.2 ∈ ∂Δ[n].obj j, z = bd B j x.1 ⟨x.2, h⟩) ∧
      ∀ f, x.1 = constSimplex Q A f j → z = (F.map f).app j (v.app j x.2) := by
    by_cases h : x.2 ∈ ∂Δ[n].obj j
    · refine ⟨bd B j x.1 ⟨x.2, h⟩, fun _ ↦ rfl, fun f hf ↦ ?_⟩
      rw [hf]
      exact hbd B j f x.2 h
    · obtain ⟨f, hf⟩ := exists_constSimplex Q A ((mem_stage.1 hx).resolve_left h)
      exact ⟨(F.map f).app j (v.app j x.2), fun h' ↦ absurd h' h, fun g hg ↦ by
        rw [constSimplex_injective Q A (hf.symm.trans hg)]⟩
  choose val hval₁ hval₂ using ex
  let g : (stage G ∂Δ[n] 1).toPrestack ⟶ F := Subprestack.desc _ val
    (by
      intro B j j' a x hx
      by_cases h : x.2 ∈ ∂Δ[n].obj j
      · have h' : (((G ⋙ tensorRight Δ[n]).obj B).map a x).2 ∈ ∂Δ[n].obj j' := ∂Δ[n].map a h
        rw [hval₁ B j x hx h, hval₁ B j' _ _ h']
        have h1 := NatTrans.naturality_apply w a (⟨x.2, h⟩ : (∂Δ[n] : SSet.{u + 1}).obj j)
        have h2 := congrArg (fun t ↦ (t.app B) x.1) ((w.app j ⟨x.2, h⟩).naturality a (𝟙 j))
        refine Eq.trans ?_ h2
        change ((w.app j' ((∂Δ[n] : SSet.{u + 1}).map a ⟨x.2, h⟩)).app j' (𝟙 j')).app B
          ((G.obj B).map a x.1) = _
        rw [h1]
        change ((w.app j ⟨x.2, h⟩).app j' (a ≫ 𝟙 j')).app B _ =
          ((w.app j ⟨x.2, h⟩).app j' (𝟙 j ≫ a)).app B _
        rw [Category.comp_id, Category.id_comp]
        rfl
      · obtain ⟨f, hf⟩ := exists_constSimplex Q A ((mem_stage.1 hx).resolve_left h)
        rw [hval₂ B j x hx f hf, hval₂ B j' _ _ f (congrArg ((G.obj B).map a) hf),
          ← NatTrans.naturality_apply]
        exact congrArg ((F.map f).app j') (NatTrans.naturality_apply v a x.2))
    (by
      intro B C f j x hx
      by_cases h : x.2 ∈ ∂Δ[n].obj j
      · rw [hval₁ B j x hx h, hval₁ C j _ _ h]
        exact congrArg (fun t ↦ t x.1) (((w.app j ⟨x.2, h⟩).app j (𝟙 j)).naturality f)
      · obtain ⟨f', hf⟩ := exists_constSimplex Q A ((mem_stage.1 hx).resolve_left h)
        rw [hval₂ B j x hx f' hf, hval₂ C j _ _ (f' ≫ f) (congrArg ((G.map f).app j) hf),
          F.map_comp]
        rfl)
  obtain ⟨g', hg'⟩ := exists_total_extension hF P hP (affineDeformation Q A) ∂Δ[n] g
  -- the extension, as a simplex of the mapping space
  let l : (affineParameters Q F A).obj (op ⦋n⦌) :=
    { app j b :=
        { app B := ↾fun x ↦ (g'.app B).app j (x, SSet.stdSimplex.objEquiv.symm b.unop)
          naturality B C f := by
            ext x
            exact prestack_naturality_apply g' f ((x, SSet.stdSimplex.objEquiv.symm b.unop) :
              ((G ⋙ tensorRight Δ[n]).obj B).obj j) }
      naturality {j j'} a b := by
        ext B x
        exact NatTrans.naturality_apply (g'.app B) a ((x, SSet.stdSimplex.objEquiv.symm b.unop) :
          ((G ⋙ tensorRight Δ[n]).obj B).obj j) }
  have hl (j) (y : (Δ[n] : SSet.{u + 1}).obj j) (j') (b : j ⟶ j') (B : SAlg k)
      (x : (G.obj B).obj j') :
      ((((SSet.yonedaEquiv.symm l).app j y).app j' b).app B) x =
        (g'.app B).app j' (x, (Δ[n] : SSet.{u + 1}).map b y) := rfl
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm l, ?_, ?_⟩
  · ext j ⟨y, hy⟩
    apply Functor.HomObj.ext
    funext j' b
    refine NatTrans.ext (funext fun B ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine (hl j y j' b B x).trans ?_
    have hy' : (Δ[n] : SSet.{u + 1}).map b y ∈ ∂Δ[n].obj j' := ∂Δ[n].map b hy
    refine (hg' B j' (x, (Δ[n] : SSet.{u + 1}).map b y) (mem_stage.2 (Or.inl hy'))).trans ?_
    refine (hval₁ B j' _ _ hy').trans ?_
    have h1 := NatTrans.naturality_apply w b (⟨y, hy⟩ : (∂Δ[n] : SSet.{u + 1}).obj j)
    change ((w.app j' ((∂Δ[n] : SSet.{u + 1}).map b ⟨y, hy⟩)).app j' (𝟙 j')).app B x = _
    rw [h1]
    change ((w.app j ⟨y, hy⟩).app j' (b ≫ 𝟙 j')).app B _ = _
    rw [Category.comp_id]
    rfl
  · ext j y
    refine (hl j y j (𝟙 j) R (constSimplex Q A (𝟙 _) j)).trans ?_
    rw [(Δ[n] : SSet.{u + 1}).map_id]
    refine (hg' R j (constSimplex Q A (𝟙 _) j, y)
      (mem_stage.2 (Or.inr (constSimplex_mem_skeleton Q A _ j)))).trans ?_
    refine (hval₂ R j _ _ (𝟙 _) rfl).trans ?_
    rw [F.map_id]
    rfl

end Evaluation

set_option linter.style.longLine false in
/-- The actual augmentation evaluator is a source affine Yoneda equivalence on every full mapping space. -/
theorem native_affine_parameter_evaluation_weak (k : Type u) [CommRing k]
    (Q : AlgebraReplacementFunctor k) (X : DerivedStack Q) :
    ∀ A : SAlg k, MathlibExt.AlgebraicGeometry.SimplicialDerivedModels.WeakEquivalence
      ((affineParameterPoint Q X.functor).app A) := by
  intro A
  have h : (affineParameterPoint Q X.functor).app A =
      evaluationAtId Q X.functor A ≫ X.functor.map (Q.augmentation.app A) :=
    (evaluationAtId_comp Q X.functor A).symm
  rw [h]
  exact weakEquivalence_comp
    (weakEquivalence_of_rlp _ (rlp_evaluationAtId Q X.functor A X.fibrant X.map_weak))
    (X.map_weak _ (Q.trivialFibration A).2)

/-- The evaluator at `A` is a boundary-lifting map to `X(Q A)`, then `X` of the augmentation. -/
theorem exists_evaluation_factorization (Q : AlgebraReplacementFunctor k) (X : DerivedStack Q)
    (A : SAlg k) : ∃ e : affineParameters Q X.functor A ⟶ X.functor.obj (Q.functor.obj A),
      SSet.modelCategoryQuillen.I.rlp e ∧
        e ≫ X.functor.map (Q.augmentation.app A) = (affineParameterPoint Q X.functor).app A :=
  ⟨evaluationAtId Q X.functor A, rlp_evaluationAtId Q X.functor A X.fibrant X.map_weak,
    evaluationAtId_comp Q X.functor A⟩

end Evaluation

end WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
