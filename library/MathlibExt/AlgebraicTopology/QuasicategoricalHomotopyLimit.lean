/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.QuasicategoricalModels
import MathlibExt.AlgebraicTopology.LinearChains
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import MathlibExt.Topology.Homotopy.BasepointChange
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith

/-!
# Categorical homotopy limits are quasicategories

For a simplicial-set diagram with a chosen categorical injective replacement, the ordinary limit
of the replacement is a quasicategory.

## References

* [J. Lurie, *Higher Topos Theory* (Lemma 2.2.5.2 and Proposition A.2.8.7)][lurie2017htt]
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted

open CategoryTheory Limits Convexity Topology SSet Opposite MonoidalCategory MonoidalClosed
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open scoped BigOperators unitInterval

universe u v w

-- Barycentric coordinates on the prism: lower vertices lie at or before k, upper vertices at
-- or after k, and t is the total lower weight. On a common face several cuts can describe
-- the same point; the weights on the two levels are nevertheless unique.
namespace Prism

private abbrev P (α : Type*) := StdSimplex ℝ α
private def sep {α : Type*} [LinearOrder α] (q : P (α ⊕ α)) (k : α) : Prop :=
  (∀ i, k < i → q.weights (.inl i) = 0) ∧ (∀ i, i < k → q.weights (.inr i) = 0)

private def base {α : Type*} (q : P (α ⊕ α)) : P α := q.map (Sum.elim id id)
private lemma base_weights {α : Type*} [Finite α] (q : P (α ⊕ α)) (i : α) :
    (base q).weights i = q.weights (.inl i) + q.weights (.inr i) := by
  classical
  let _ := Fintype.ofFinite α
  simp [base, StdSimplex.weights_map, Finsupp.mapDomain_fintype, Fintype.sum_sum_type,
    Finsupp.single_apply]

private def time {α : Type*} [Fintype α] (q : P (α ⊕ α)) : I :=
  ⟨∑ i, q.weights (.inl i), Finset.sum_nonneg (fun _ _ ↦ q.weights_nonneg _), by
    have h := q.total_of_fintype
    rw [Fintype.sum_sum_type] at h
    linarith [show 0 ≤ ∑ i : α, q.weights (.inr i) from
      Finset.sum_nonneg (fun _ _ ↦ q.weights_nonneg _)]⟩

private lemma sort_unique {α : Type*} [Fintype α] [LinearOrder α] {q r : P (α ⊕ α)}
    {k j : α} (hq : sep q k) (hr : sep r j) (hb : base q = base r) (ht : time q = time r) :
    q = r := by
  have hsum (i : α) : q.weights (.inl i) + q.weights (.inr i) =
      r.weights (.inl i) + r.weights (.inr i) := by rw [← base_weights, ← base_weights, hb]
  have bound (i : α) (hi : r.weights (.inl i) < q.weights (.inl i)) : j ≤ i ∧ i ≤ k := by
    constructor
    · by_contra! hn
      linarith [hsum i, hr.2 i hn, q.weights_nonneg (.inr i)]
    · by_contra! hn
      linarith [hq.1 i hn, r.weights_nonneg (.inl i)]
  have H : (∀ i, q.weights (.inl i) ≤ r.weights (.inl i)) ∨
      (∀ i, r.weights (.inl i) ≤ q.weights (.inl i)) := by
    by_contra! hh
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hh
    obtain ⟨h₁, h₂⟩ := bound a ha
    have h₃ : k ≤ b := by
      by_contra! hn
      linarith [hsum b, hq.2 b hn, r.weights_nonneg (.inr b)]
    have h₄ : b ≤ j := by
      by_contra! hn
      linarith [hr.1 b hn, q.weights_nonneg (.inl b)]
    have := le_antisymm (h₂.trans h₃) (h₄.trans h₁)
    subst b; exact ha.not_gt hb
  have ht' := congrArg Subtype.val ht
  have equal (i : α) : q.weights (.inl i) = r.weights (.inl i) := by
    rcases H with h | h
    · exact (Finset.sum_eq_sum_iff_of_le (fun z _ ↦ h z)).1 ht' i (Finset.mem_univ _)
    · exact ((Finset.sum_eq_sum_iff_of_le (fun z _ ↦ h z)).1 ht'.symm i (Finset.mem_univ _)).symm
  ext (i | i)
  · exact equal i
  · linarith [equal i, hsum i]

private lemma sort_exists {n : ℕ} (x : P (Fin (n + 1))) (t : I) :
    ∃ (q : P (Fin (n + 1) ⊕ Fin (n + 1))) (k : Fin (n + 1)),
      sep q k ∧ base q = x ∧ time q = t := by
  classical
  let s := Finset.univ.filter fun i : Fin (n + 1) ↦ (t : ℝ) ≤ ∑ j ∈ Finset.Iic i, x.weights j
  have hs : s.Nonempty := ⟨⊤, by simpa [s] using t.2.2⟩
  let k := s.min' hs
  let b := ∑ j ∈ Finset.Iio k, x.weights j
  have h₁ : b ≤ t := by
    by_cases hk : k.val = 0
    · have hk' : k = 0 := Fin.ext hk
      have hz : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext i; simp
      simpa [b, hk', hz] using t.2.1
    · let i : Fin (n + 1) := ⟨k.val - 1, by omega⟩
      have hi : i < k := by change k.val - 1 < k.val; omega
      have hi' : i ∉ s := fun h ↦ hi.not_ge (s.min'_le i h)
      have he : Finset.Iio k = Finset.Iic i := by
        ext j
        simp only [Finset.mem_Iio, Finset.mem_Iic]
        change j.val < k.val ↔ j.val ≤ k.val - 1
        omega
      apply le_of_lt <| lt_of_not_ge ?_
      exact fun h ↦ hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ h⟩)
  have h₂ : (t : ℝ) ≤ x.weights k + b := by
    have h := (Finset.mem_filter.mp (s.min'_mem hs)).2
    rwa [Finset.Iic_eq_cons_Iio, Finset.sum_cons] at h
  let l (i : Fin (n + 1)) :=
    (if i < k then x.weights i else 0) + (if i = k then (t : ℝ) - b else 0)
  have hl (i) : 0 ≤ l i ∧ l i ≤ x.weights i := by
    have hx := x.weights_nonneg i
    dsimp [l]; split_ifs <;> subst_vars <;> simp_all
  have htot : ∑ i, l i = (t : ℝ) := by
    simp only [l, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_filter]
    have h : Finset.univ.filter (fun i ↦ i < k) = Finset.Iio k := by ext; simp
    rw [h]; dsimp [b]; ring
  let W := Sum.elim l (fun i ↦ x.weights i - l i)
  let q : P (Fin (n + 1) ⊕ Fin (n + 1)) := {
    weights := Finsupp.equivFunOnFinite.symm W
    nonneg := by
      rintro (i | i)
      · exact (hl i).1
      · exact sub_nonneg.mpr (hl i).2
    total := by simp [Finsupp.sum_fintype, W, Fintype.sum_sum_type, Finset.sum_sub_distrib] }
  refine ⟨q, k, ⟨fun i h ↦ ?_, fun i h ↦ ?_⟩, ?_, Subtype.ext htot⟩
  · change l i = 0; simp [l, not_lt_of_gt h, h.ne']
  · change x.weights i - l i = 0; simp [l, h, h.ne]
  · apply StdSimplex.ext; ext i
    rw [base_weights]; change l i + (x.weights i - l i) = _; ring

private abbrev ix (n : SimplexCategory) := Fin (n.len + 1)
private abbrev cell (n : SimplexCategory) := Σ k : ix n, {q : P (ix n ⊕ ix n) // sep q k}
private def marginal (n : SimplexCategory) : C(cell n, P (ix n) × I) where
  toFun c := (base c.2.val, time c.2.val)
  continuous_toFun := continuous_sigma (fun _ ↦
    ((StdSimplex.continuous_map ℝ _).comp continuous_subtype_val).prodMk
      ((continuous_finsetSum _ (fun (i : ix n) _ ↦ (StdSimplex.continuous_weights_apply ℝ
        (Sum.inl i : ix n ⊕ ix n)).comp continuous_subtype_val)).subtype_mk _))

private lemma marginal_quotient (n : SimplexCategory) : IsQuotientMap (marginal n) := by
  have hc (k : ix n) : IsClosed {q : P (ix n ⊕ ix n) | sep q k} := by
    simp only [sep, Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter <;> exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (StdSimplex.continuous_weights_apply ℝ _) continuous_const
  have instCell (k : ix n) : CompactSpace {q : P (ix n ⊕ ix n) // sep q k} :=
    isCompact_iff_compactSpace.mp (hc k).isCompact
  have instT2 : T2Space (P (ix n)) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  apply (marginal n).continuous.isClosedMap.isQuotientMap (marginal n).continuous
  rintro ⟨x, t⟩
  obtain ⟨q, k, hq, hx, ht⟩ := sort_exists x t
  exact ⟨⟨k, q, hq⟩, Prod.ext hx ht⟩

-- Encode both blocks in one ordinal. Clipping at k makes the projection monotone even on
-- vertices outside the support, so each cell can be evaluated on one simplicial operator.
private abbrev double (n : SimplexCategory) := AugmentedSimplexCategory.tensorObjOf n n

private abbrev blockCast (n : SimplexCategory) := Fin.castOrderIso (Nat.succ_add n.len (n.len + 1))

private abbrev enc (n : SimplexCategory) : ix n ⊕ ix n ≃ ix (double n) :=
  finSumFinEquiv.trans (blockCast n).toEquiv

private lemma enc_inl (n : SimplexCategory) (i : ix n) :
    enc n (.inl i) = (AugmentedSimplexCategory.inl' n n).toOrderHom i :=
  (AugmentedSimplexCategory.inl'_eval n n i).symm

private lemma enc_inr (n : SimplexCategory) (i : ix n) :
    enc n (.inr i) = (AugmentedSimplexCategory.inr' n n).toOrderHom i :=
  (AugmentedSimplexCategory.inr'_eval n n i).symm

private def ordBlocks {n m : SimplexCategory} (f g : ix n →o ix m) (h : ∀ i j, f i ≤ g j) :
    double n ⟶ m := SimplexCategory.Hom.mk <| OrderHom.comp
    (f := (blockCast n).symm.toOrderEmbedding.toOrderHom) {
  toFun := Fin.addCases (m := n.len + 1) (n := n.len + 1) f g
  monotone' := by
    intro a b hab
    cases a using Fin.addCases (m := n.len + 1) (n := n.len + 1) <;>
      cases b using Fin.addCases (m := n.len + 1) (n := n.len + 1) <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
    · exact f.monotone hab
    · apply h
    · simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at hab; omega
    · exact g.monotone ((Fin.natAdd_le_natAdd_iff _).mp hab) }

private lemma ordLeft {n m : SimplexCategory} (f g : ix n →o ix m) (h) (i : ix n) :
    (ordBlocks f g h).toOrderHom (enc n (.inl i)) = f i := by
  exact Fin.addCases_left (m := n.len + 1) (n := n.len + 1) (motive := fun _ ↦ ix m)
    (left := ⇑f) (right := ⇑g) i
private lemma ordRight {n m : SimplexCategory} (f g : ix n →o ix m) (h) (i : ix n) :
    (ordBlocks f g h).toOrderHom (enc n (.inr i)) = g i := by
  exact Fin.addCases_right (m := n.len + 1) (n := n.len + 1) (motive := fun _ ↦ ix m)
    (left := ⇑f) (right := ⇑g) i

private abbrev lo {n : SimplexCategory} (k : ix n) := OrderHom.id ⊓ OrderHom.const (ix n) k
private abbrev hi {n : SimplexCategory} (k : ix n) := OrderHom.id ⊔ OrderHom.const (ix n) k
private def clip {n : SimplexCategory} (k : ix n) : double n ⟶ n :=
  ordBlocks (lo k) (hi k) (fun _ _ ↦ (min_le_right ..).trans (le_max_right ..))

private def levels (n : SimplexCategory) : double n ⟶ SimplexCategory.mk 1 :=
  ordBlocks (.const _ 0) (.const _ 1) (fun _ _ ↦ show (0 : Fin 2) ≤ 1 by decide)

private abbrev doubleMap {n m : SimplexCategory} (f g : ix n →o ix m) : double n ⟶ double m :=
  AugmentedSimplexCategory.tensorHomOf (SimplexCategory.Hom.mk f) (SimplexCategory.Hom.mk g)

private lemma double_enc {n m : SimplexCategory} (f g : ix n →o ix m) (a : ix n ⊕ ix n) :
    (doubleMap f g).toOrderHom (enc n a) = enc m (Sum.map f g a) := by
  let F : WithInitial.of n ⟶ WithInitial.of m := SimplexCategory.Hom.mk f
  let G : WithInitial.of n ⟶ WithInitial.of m := SimplexCategory.Hom.mk g
  cases a with
  | inl i =>
    simp only [Sum.map_inl, enc_inl]
    exact congrArg (fun h ↦ (WithInitial.down (Y := n) (X := double m) h).toOrderHom i)
      (AugmentedSimplexCategory.inl_comp_tensorHom F G)
  | inr i =>
    simp only [Sum.map_inr, enc_inr]
    exact congrArg (fun h ↦ (WithInitial.down (Y := n) (X := double m) h).toOrderHom i)
      (AugmentedSimplexCategory.inr_comp_tensorHom F G)

private lemma map_enc {n m : SimplexCategory} (f g : ix n →o ix m) (q : P (ix n ⊕ ix n)) :
    StdSimplex.map (doubleMap f g) (q.map (enc n)) = (q.map (Sum.map f g)).map (enc m) := by
  rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
  exact congrArg (fun g ↦ q.map g) (funext (double_enc f g))

open scoped Simplicial

private def atSimplex {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)
    {n m : SimplexCategory} (x : X.obj (op n)) (c : m ⟶ n) (l : m ⟶ ⦋1⦌) : C(P (ix m), T) :=
  T.toSSetObjEquiv _ (H.app _ (X.map c.op x, stdSimplex.objEquiv.symm l))

private lemma atSimplex_comp {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)
    {n m s : SimplexCategory} (x : X.obj (op n)) (c : m ⟶ n) (l : m ⟶ ⦋1⦌) (d : s ⟶ m)
    (w : P (ix s)) : atSimplex H x (d ≫ c) (d ≫ l) w = atSimplex H x c l (w.map d) := by
  let y : (X ⊗ Δ[1]).obj (op m) := (X.map c.op x, stdSimplex.objEquiv.symm l)
  have h := congrArg (fun f ↦ f y) (H.naturality d.op)
  rw [atSimplex, op_comp, Functor.map_comp_apply]
  exact (congrArg (fun z ↦ T.toSSetObjEquiv (op s) z w) h).trans
    (TopCat.toSSetObjEquiv_naturality_apply d (H.app _ y) w)

private def cellEval {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)
    {n : SimplexCategory} (x : X.obj (op n)) : C(cell n, T) where
  toFun a := atSimplex H x (clip a.1) (levels n) (a.2.val.map (enc n))
  continuous_toFun := continuous_sigma fun k ↦ (atSimplex H x (clip k) (levels n)).continuous.comp
    ((StdSimplex.continuous_map ℝ _).comp continuous_subtype_val)

private lemma map_supported {α : Type*} (q : P α) (f : α → α)
    (hf : ∀ i ∈ q.weights.support, f i = i) : q.map f = q := by
  rw [← StdSimplex.map_id q]
  conv_lhs => rw [StdSimplex.map_id]
  exact StdSimplex.ext (Finsupp.mapDomain_congr hf)

private lemma ord_ext {n m : SimplexCategory} {f g : double n ⟶ m}
    (h : ∀ a, f.toOrderHom (enc n a) = g.toOrderHom (enc n a)) : f = g :=
  SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ fun i ↦ by
    obtain ⟨a, rfl⟩ := (enc n).surjective i
    exact h a)

private lemma cell_agree {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)
    {n : SimplexCategory} (x : X.obj (op n)) :
    Function.FactorsThrough (cellEval H x) (marginal n) := by
  rintro ⟨k, q, hq⟩ ⟨j, r, hr⟩ h
  obtain rfl := sort_unique hq hr (congrArg Prod.fst h) (congrArg Prod.snd h)
  let f := lo (min k j)
  let g := hi (max k j)
  let d := doubleMap f g
  have hw : StdSimplex.map d (q.map (enc n)) = q.map (enc n) := by
    rw [map_enc, map_supported]
    rintro (a | a) ha
    · change Sum.inl (min a (min k j)) = _
      have hn := Finsupp.mem_support_iff.mp ha
      exact congrArg Sum.inl (min_eq_left (le_min (le_of_not_gt (fun h ↦ hn (hq.1 a h)))
        (le_of_not_gt (fun h ↦ hn (hr.1 a h)))))
    · change Sum.inr (max a (max k j)) = _
      have hn := Finsupp.mem_support_iff.mp ha
      exact congrArg Sum.inr (max_eq_left (max_le (le_of_not_gt (fun h ↦ hn (hq.2 a h)))
        (le_of_not_gt (fun h ↦ hn (hr.2 a h)))))
  have hc : d ≫ clip k = d ≫ clip j := by
    apply ord_ext
    rintro (a | a) <;>
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        d, double_enc, Sum.map_inl, Sum.map_inr, clip, ordLeft, ordRight]
    · change min (min a (min k j)) k = min (min a (min k j)) j; grind
    · change max (max a (max k j)) k = max (max a (max k j)) j; grind
  change atSimplex H x (clip k) _ _ = atSimplex H x (clip j) _ _
  rw [← hw, ← atSimplex_comp, ← atSimplex_comp, hc]

private def prism {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)
    {n : SimplexCategory} (x : X.obj (op n)) : C(P (ix n) × I, T) :=
  (marginal_quotient n).lift (cellEval H x) (cell_agree H x)

private lemma prism_cell {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)
    {n : SimplexCategory} (x : X.obj (op n)) (q : P (ix n ⊕ ix n)) (k : ix n) (hq : sep q k) :
    prism H x (base q, time q) = atSimplex H x (clip k) (levels n) (q.map (enc n)) :=
  ContinuousMap.congr_fun ((marginal_quotient n).lift_comp (cellEval H x) (cell_agree H x))
    ⟨k, q, hq⟩

private def side {α : Type*} : α ⊕ α → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private lemma time_eq {α : Type*} [Fintype α] (q : P (α ⊕ α)) :
    (time q : ℝ) = (q.map side).weights 0 := by
  classical
  simp [time, side, StdSimplex.weights_map, Finsupp.mapDomain_fintype, Fintype.sum_sum_type]

private lemma levelL {n : SimplexCategory} (i : ix n) :
    (levels n).toOrderHom (enc n (.inl i)) = 0 :=
  ordLeft (m := ⦋1⦌) (.const _ 0) (.const _ 1) (fun _ _ ↦ show (0 : Fin 2) ≤ 1 by decide) i

private lemma levelR {n : SimplexCategory} (i : ix n) :
    (levels n).toOrderHom (enc n (.inr i)) = 1 :=
  ordRight (m := ⦋1⦌) (.const _ 0) (.const _ 1) (fun _ _ ↦ show (0 : Fin 2) ≤ 1 by decide) i

private lemma prism_natural {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)
    {n m : SimplexCategory} (f : n ⟶ m) (x : X.obj (op m)) (z : P (ix n)) (t : I) :
    prism H (X.map f.op x) (z, t) = prism H x (z.map f, t) := by
  obtain ⟨q, k, hq, rfl, rfl⟩ := sort_exists z t
  let F := f.toOrderHom
  let r := q.map (Sum.map F F)
  have hr : sep r (F k) := by
    constructor <;> intro i hi <;> apply Finsupp.mapDomain_of_notMem_image_support <;>
      rintro ⟨(a | a), ha, e⟩ <;> cases e
    · exact Finsupp.mem_support_iff.mp ha (hq.1 _ (F.monotone.reflect_lt hi))
    · exact Finsupp.mem_support_iff.mp ha (hq.2 _ (F.monotone.reflect_lt hi))
  have hb : base r = (base q).map f := by
    unfold base r
    rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
    congr 1
    funext a
    cases a <;> rfl
  have ht : time r = time q := by
    apply Subtype.ext; rw [time_eq, time_eq]; dsimp only [r]; rw [← StdSimplex.map_comp]
    have e : side ∘ Sum.map F F = side := by funext a; cases a <;> rfl
    rw [e]
  rw [prism_cell H _ _ _ hq, ← hb, ← ht, prism_cell H _ _ _ hr, ← map_enc, ← atSimplex_comp]
  have hc : doubleMap F F ≫ clip (F k) = clip k ≫ f := by
    apply ord_ext
    rintro (a | a) <;>
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        double_enc, Sum.map_inl, Sum.map_inr, clip, ordLeft, ordRight]
    · exact (F.monotone.map_min ..).symm
    · exact (F.monotone.map_max ..).symm
  have hl : doubleMap F F ≫ levels m = levels n := by
    apply ord_ext
    rintro (a | a) <;>
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        double_enc, Sum.map_inl, Sum.map_inr, levelL, levelR]
  rw [hc, hl]; simp [atSimplex, op_comp]

-- Transpose the compatible family of prism evaluations through the realization–singular adjunction.
private def prismTranspose {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T) :
    X ⟶ TopCat.toSSet.obj (TopCat.of C(I, T)) where
  app _ := ↾fun x ↦ (TopCat.toSSetObjEquiv _ _).symm (prism H x).curry
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext z t
    exact prism_natural H f.unop x z t

private def inclBlock (n : SimplexCategory) (b : Bool) : n ⟶ double n :=
  if b then AugmentedSimplexCategory.inr' n n else AugmentedSimplexCategory.inl' n n

private def sliceEnd {X : SSet.{u}} (b : Bool) : X ⟶ X ⊗ Δ[1] := if b then ι₁ else ι₀

private lemma prism_end {X : SSet.{u}} {T : TopCat.{u}} (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)
    {n : SimplexCategory} (x : X.obj (op n)) (w : P (ix n)) (b : Bool) :
    prism H x (w, if b then 0 else 1) = T.toSSetObjEquiv _ ((sliceEnd b ≫ H).app _ x) w := by
  let tag : ix n → ix n ⊕ ix n := if b then Sum.inr else Sum.inl
  let k : ix n := if b then ⊥ else ⊤
  let q := w.map tag
  have hq : sep q k := by
    cases b <;> constructor <;> intro i hi <;> first
      | exact False.elim ((not_lt_of_ge (show _ ≤ _ from le_top)) hi)
      | exact False.elim ((not_lt_of_ge (show _ ≤ _ from bot_le)) hi)
      | apply Finsupp.mapDomain_of_notMem_range; simp [tag]
  have hb : base q = w := by
    unfold base q; rw [← StdSimplex.map_comp]; cases b <;> exact StdSimplex.map_id _
  have ht : time q = (if b then 0 else 1) := by
    apply Subtype.ext; rw [time_eq]; unfold q; rw [← StdSimplex.map_comp]
    cases b <;> simp [tag, side]
  rw [← hb, ← ht, prism_cell H _ _ _ hq, hb]
  change atSimplex H x (clip k) (levels n) ((w.map tag).map (enc n)) = _
  have htag (i : ix n) : enc n (tag i) = (inclBlock n b).toOrderHom i := by
    cases b
    · exact enc_inl n i
    · exact enc_inr n i
  have he : (w.map tag).map (enc n) = w.map (inclBlock n b) := by
    rw [← StdSimplex.map_comp]
    exact congrArg (fun f ↦ w.map f) (funext htag)
  rw [he, ← atSimplex_comp]
  have hc : inclBlock n b ≫ clip k = 𝟙 _ := by
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i
    change (clip k).toOrderHom ((inclBlock n b).toOrderHom i) = i
    rw [← htag]
    cases b
    · change (clip (⊤ : ix n)).toOrderHom (enc n (.inl i)) = i
      rw [clip, ordLeft]; exact min_eq_left le_top
    · change (clip (⊥ : ix n)).toOrderHom (enc n (.inr i)) = i
      rw [clip, ordRight]; exact max_eq_left bot_le
  have hid : X.map (𝟙 (op n)) x = x := by simp
  rw [hc]
  apply congrArg (fun z : (X ⊗ Δ[1]).obj (op n) ↦ T.toSSetObjEquiv _ (H.app _ z) w)
  apply Prod.ext
  · cases b <;> exact hid
  · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i
    change (levels n).toOrderHom ((inclBlock n b).toOrderHom i) = _
    rw [← htag]
    cases b
    · exact levelL i
    · exact levelR i

private def evalPath (T : TopCat.{u}) (t : I) : TopCat.of C(I, T) ⟶ T :=
  TopCat.ofHom ⟨fun g ↦ g t, continuous_eval_const t⟩

private lemma realized_homotopy {X Y : SSet.{u}} (F : X ⊗ Δ[1] ⟶ Y) :
    (toTop.map (ι₁ ≫ F)).hom.Homotopic (toTop.map (ι₀ ≫ F)).hom := by
  let H := F ≫ sSetTopAdj.unit.app Y
  let h := (sSetTopAdj.homEquiv X _).symm (prismTranspose H)
  have ends (b : Bool) : h ≫ evalPath (toTop.obj Y) (if b then 0 else 1) =
      toTop.map (sliceEnd b ≫ F) := by
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [sSetTopAdj.homEquiv_naturality_right, sSetTopAdj.homEquiv_unit X _ (toTop.map _)]
    rewrite [show sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (toTop.map (sliceEnd b ≫ F)) =
      (sliceEnd b ≫ F) ≫ sSetTopAdj.unit.app Y from (sSetTopAdj.unit.naturality _).symm]
    simp only [h, Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext w
    exact prism_end H x w b
  refine ⟨{
    toFun := fun z ↦ (h z.2) z.1
    continuous_toFun :=
      continuous_eval.comp ((h.hom.continuous.comp continuous_snd).prodMk continuous_fst)
    map_zero_left := fun x ↦ ?_
    map_one_left := fun x ↦ ?_ }⟩
  · exact congrArg (fun f ↦ f x) (ends true)
  · exact congrArg (fun f ↦ f x) (ends false)

end Prism

open scoped Simplicial

-- The right lifting property supplies a section and a homotopy from its composite to the identity.

private def endsOf (X : SSet.{u}) : SSet.{u} where
  obj n := X.obj n × Bool
  map f := ↾fun z ↦ (X.map f z.1, z.2)
  map_id n := by apply ConcreteCategory.hom_ext; intro z; exact Prod.ext (by simp) rfl
  map_comp f g := by apply ConcreteCategory.hom_ext; intro z; exact Prod.ext (by simp) rfl

private def onEnds {X Y : SSet.{u}} (f g : X ⟶ Y) : endsOf X ⟶ Y where
  app n := ↾fun (x, b) ↦ if b then g.app n x else f.app n x
  naturality m n h := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, (_ | _)⟩
    · exact f.naturality_apply h x
    · exact g.naturality_apply h x

/-- A simplicial map lifting against all monomorphisms is a weak equivalence on realization. -/
public lemma weak_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet).rlp p) : WeakEquivalence p := by
  have := hp (⊥ : Y.Subcomplex).ι inferInstance
  let s₀ : CommSq (Subcomplex.isInitialBot.to X) (⊥ : Y.Subcomplex).ι p (𝟙 Y) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := s₀.lift
  have hs : s ≫ p = 𝟙 Y := s₀.fac_right
  let i := onEnds (ι₀ (X := X)) ι₁
  have hi : Mono i := by
    apply (NatTrans.mono_iff_mono_app _).mpr; intro n
    apply (CategoryTheory.mono_iff_injective _).mpr
    rintro ⟨x, b⟩ ⟨y, c⟩ h
    cases b <;> cases c
    · exact Prod.ext (congrArg (fun z : (X ⊗ Δ[1]).obj n ↦ z.1) h) rfl
    · have bad := congrArg (fun z : (X ⊗ Δ[1]).obj n ↦ (stdSimplex.objEquiv z.2).toOrderHom 0) h
      exact absurd bad (by decide : (0 : Fin 2) ≠ 1)
    · have bad := congrArg (fun z : (X ⊗ Δ[1]).obj n ↦ (stdSimplex.objEquiv z.2).toOrderHom 0) h
      exact absurd bad (by decide : (1 : Fin 2) ≠ 0)
    · exact Prod.ext (congrArg (fun z : (X ⊗ Δ[1]).obj n ↦ z.1) h) rfl
  have := hp i hi
  let q : CommSq (onEnds (𝟙 X) (p ≫ s)) i p (CartesianMonoidalCategory.fst _ _ ≫ p) := by
    constructor
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, (_ | _)⟩
    · rfl
    · exact congrArg (fun f ↦ f x) (NatTrans.congr_app (show (p ≫ s) ≫ p = p by simp [hs]) n)
  have h₀ : ι₀ ≫ q.lift = 𝟙 X := by
    ext n x
    exact congrArg (fun g ↦ g (x, false)) (NatTrans.congr_app q.fac_left n)
  have h₁ : ι₁ ≫ q.lift = p ≫ s := by
    ext n x
    exact congrArg (fun g ↦ g (x, true)) (NatTrans.congr_app q.fac_left n)
  have H := Prism.realized_homotopy q.lift
  rw [h₁, h₀, toTop.map_comp, toTop.map_id] at H
  let E : ContinuousMap.HomotopyEquiv (toTop.obj X) (toTop.obj Y) := {
    toFun := (toTop.map p).hom
    invFun := (toTop.map s).hom
    left_inv := H
    right_inv := by
      change (toTop.map s ≫ toTop.map p).hom.Homotopic (ContinuousMap.id _)
      rw [← toTop.map_comp, hs, toTop.map_id]; exact .refl _ }
  apply (isWeakHomotopyEquivalence_iff_bijective _).mpr
  refine ⟨?_, fun x n ↦ HomotopyGroup.mapOfEqMonoidHom_bijective_of_homotopyEquiv E n x⟩
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨TopCat.zerothHomotopyMap (toTop.map s), ?_, ?_⟩
  · intro a; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact ZerothHomotopy.sound (H.some.evalAt x)
  · intro a
    rw [← TopCat.zerothHomotopyMap_comp_apply, ← toTop.map_comp, hs, toTop.map_id,
      TopCat.zerothHomotopyMap_id_apply]

-- Color both endpoints to embed a given edge, even when its image is a loop. The coloring
-- has an inverse edge and both inverse triangles, which can then be lifted together.
private abbrev colors : SSet.{u} := AlgebraicTopology.linSSet (ULift.{u} (Fin 2))

private def colorMap : Δ[1] ⟶ colors.{u} where
  app _ := ↾fun x i ↦ ⟨(stdSimplex.objEquiv x).toOrderHom i⟩
  naturality _ _ _ := rfl

private lemma mono_colorMap : Mono colorMap.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  apply (CategoryTheory.mono_iff_injective _).2
  intro x y h
  apply stdSimplex.objEquiv.injective
  ext i
  exact congrArg (fun z : colors.obj n ↦ (z i).down.val) h

private lemma reflectEdge {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet).rlp p) (e : X _⦋1⦌)
    (he : IsEquivalenceEdge Y (p.app _ e)) : IsEquivalenceEdge X e := by
  let i : Δ[1] ⟶ Y ⊗ colors := CartesianMonoidalCategory.lift (yonedaEquiv.symm e ≫ p) colorMap
  have : Mono colorMap.{u} := mono_colorMap
  have : Mono i := mono_of_mono_fac (show i ≫ CartesianMonoidalCategory.snd _ _ = colorMap from
    CartesianMonoidalCategory.lift_snd ..)
  have := hp i this
  let sq : CommSq (yonedaEquiv.symm e) i p (CartesianMonoidalCategory.fst _ _) :=
    ⟨(CartesianMonoidalCategory.lift_fst ..).symm⟩
  let d : (Y ⊗ colors) _⦋1⦌ := (p.app _ e, fun i ↦ ⟨i⟩)
  have hd : IsEquivalenceEdge (Y ⊗ colors) d := by
    obtain ⟨g, a, b, ha, hb, hc, hd, he, hf⟩ := he
    let g' : colors _⦋1⦌ := fun i ↦ if i = 0 then ⟨1⟩ else ⟨0⟩
    let a' : colors _⦋2⦌ := fun i ↦ if i = 1 then ⟨1⟩ else ⟨0⟩
    let b' : colors _⦋2⦌ := fun i ↦ if i = 1 then ⟨0⟩ else ⟨1⟩
    refine ⟨(g, g'), (a, a'), (b, b'), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply Prod.ext <;> first | assumption | (funext j; fin_cases j <;> rfl)
  have h : sq.lift.app _ d = e := by
    let id₁ := stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌)
    have hid : (yonedaEquiv.symm e).app _ id₁ = e := yonedaEquiv_symm_app_id e
    have hdi : i.app _ id₁ = d := Prod.ext (congrArg (p.app _) hid) rfl
    have hl : sq.lift.app _ (i.app _ id₁) = (yonedaEquiv.symm e).app _ id₁ :=
      congrArg (fun f ↦ f id₁) (NatTrans.congr_app sq.fac_left _)
    rwa [hdi, hid] at hl
  rw [← h]
  exact hd.map sq.lift

private lemma core_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet).rlp p) :
    (MorphismProperty.monomorphisms SSet).rlp (coreMap p) := by
  intro A B i hi
  have := hp i hi
  constructor
  intro a b s
  have comm : coreMap p ≫ (coreSubcomplex Y).ι = (coreSubcomplex X).ι ≫ p := rfl
  let q : CommSq (a ≫ (coreSubcomplex X).ι) i p (b ≫ (coreSubcomplex Y).ι) :=
    ⟨by rw [Category.assoc, ← comm, ← Category.assoc, s.w, Category.assoc]⟩
  have hr : Subcomplex.range q.lift ≤ coreSubcomplex X := by
    rintro n _ ⟨z, rfl⟩ j k hjk
    apply reflectEdge hp
    rw [NatTrans.naturality_apply]
    have h : p.app n (q.lift.app n z) = (b.app n z).val :=
      congrArg (fun f ↦ f z) (NatTrans.congr_app q.fac_right n)
    rw [h]
    exact (b.app n z).property j k hjk
  let g := Subcomplex.lift q.lift hr
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (cancel_mono (coreSubcomplex X).ι).mp
    simp [g]
  · apply (cancel_mono (coreSubcomplex Y).ι).mp
    simp [g, Category.assoc, comm]

-- Use the pushout-product theorem in the closed structure, identifying enriched precomposition
-- with the contravariant action of the internal Hom.
private theorem pre_rlp {A B : SSet.{u}} {i : A ⟶ B} (hi : innerAnodyneExtensions i)
    (Z : SSet.{u}) [Quasicategory Z] :
    (MorphismProperty.monomorphisms SSet).rlp (precomposition i Z) := by
  intro U V j hj
  have : Mono j := hj
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  let sq' := Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from Z) terminalIsTerminal
  have he : precomposition i Z = (pre i).app Z := by
    ext n x
    apply Functor.functorHom_ext
    intro m f
    ext a
    change x.app m f (i.app m a) = x.app m (f ≫ 𝟙 m) (i.app m a)
    rw [Category.comp_id]
  rw [he]
  change HasLiftingProperty j sq'.π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq sq']
  apply innerAnodyneExtensions_pushoutObjObjι' sq hi
  rw [← innerFibration_iff]
  infer_instance

/-- The native limit of the categorical replacement is a quasicategory. -/
public theorem categorical_homotopy_limit_quasicategory (J : Type v) [Category.{w} J]
    (D : J ⥤ SSet.{max u v w}) (R : CategoricalDiagramReplacement.{u, v, w} D) :
  SSet.Quasicategory (homotopyLimit.{u, v, w} R) := by
  change Quasicategory (limit R.diagram)
  constructor
  intro n k f h₀ hₙ
  let i := (Functor.const J).map Λ[n + 2, k].ι
  let a := (Functor.const J).map f ≫ (limit.cone R.diagram).π
  have hc : CategoricalWeakEquivalence.{max u v w} Λ[n + 2, k].ι := fun Z hZ ↦
    weak_of_rlp (core_rlp (pre_rlp (.horn_ι h₀ hₙ) Z))
  obtain ⟨g, hg⟩ := R.fibrant _ _ i (fun _ ↦ ⟨inferInstanceAs (Mono Λ[n + 2, k].ι), hc⟩) a
  refine ⟨limit.lift R.diagram ⟨_, g⟩, limit.hom_ext (fun j ↦ ?_)⟩
  rw [Category.assoc, limit.lift_π]
  exact (NatTrans.congr_app hg j).symm

end WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted
