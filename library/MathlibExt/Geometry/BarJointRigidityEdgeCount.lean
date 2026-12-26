/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.BarJointRigidity

import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.TypeStar
import MathlibExt.Analysis.Normed.Module.RankLowerSemicontinuous
import MathlibExt.Geometry.Manifold.Sard
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Edge count of generically globally rigid graphs

A generically globally rigid graph in positive dimension `d`
on a finite vertex type with at least `d + 2` vertices satisfies
`d * |V| + 1 ≤ |E| + (d + 1).choose 2`.

## References

* [B. Hendrickson, *Conditions for unique graph realizations*
  (pp. 65–84)][hendrickson1992unique] (not read; unverified).
* [S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
  reconstruction in the haploid setting using rigidity theory* (Lemma 4.4)][dewar2024singlecell].
-/

namespace MathlibExt.Geometry.BarJointRigidityWanted

open MathlibExt.Geometry.Rigidity
open scoped RealInnerProductSpace Polynomial

private theorem generic_on_line {ι : Type*} [Finite ι] {p : ι → ℝ}
    (hp : AlgebraicIndependent ℚ p) (v : ι → ℝ) :
    ∃ t : ℝ, t ≠ 0 ∧ AlgebraicIndependent ℚ (fun i ↦ p i + t * v i) := by
  classical
  let line (i : ι) : ℝ[X] := Polynomial.C (p i) + Polynomial.X * Polynomial.C (v i)
  let P (f : MvPolynomial ι ℚ) := MvPolynomial.aeval line f
  have heval (t : ℝ) (f : MvPolynomial ι ℚ) :
      (P f).eval t = MvPolynomial.aeval (fun i ↦ p i + t * v i) f := by
    let ev := (Polynomial.aeval t : ℝ[X] →ₐ[ℝ] ℝ).restrictScalars ℚ
    change ev (MvPolynomial.aeval line f) = _
    rw [MvPolynomial.comp_aeval_apply]
    simp [ev, line]
    simp only [mul_comm t]
  have hP (f : {f : MvPolynomial ι ℚ // f ≠ 0}) : P f ≠ 0 := by
    intro h
    have h0 := heval 0 f
    simp [h] at h0
    exact f.2 (hp.eq_zero_of_aeval_eq_zero _ h0.symm)
  let bad := ⋃ f : {f : MvPolynomial ι ℚ // f ≠ 0}, {t : ℝ | (P f).IsRoot t}
  have hc : bad.Countable := Set.countable_iUnion fun f ↦
    (Polynomial.finite_setOfPred_isRoot (hP f)).countable
  have hne : insert 0 bad ≠ Set.univ := fun h ↦ Set.not_countable_univ (h ▸ hc.insert 0)
  obtain ⟨t, ht⟩ : ∃ t, t ∉ insert 0 bad := by
    by_contra! h
    exact hne (Set.eq_univ_of_forall h)
  refine ⟨t, fun h ↦ ht (Or.inl h), algebraicIndependent_iff.mpr ?_⟩
  intro f hf
  by_contra h
  apply ht <| Or.inr (Set.mem_iUnion.mpr ⟨⟨f, h⟩, ?_⟩)
  exact (heval t f).trans hf

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem symmetric_dist {d : ℕ} (a b x y : E d) (t : ℝ) (ht : t ≠ 0) :
    dist (a - t • x) (b - t • y) = dist (a + t • x) (b + t • y) ↔
      ⟪a - b, x - y⟫ = 0 := by
  rw [dist_eq_norm, dist_eq_norm,
    show a - t • x - (b - t • y) = (a - b) - t • (x - y) by rw [smul_sub]; abel,
    show a + t • x - (b + t • y) = (a - b) + t • (x - y) by rw [smul_sub]; abel,
    ← pow_left_inj₀ (n := 2) (norm_nonneg _) (norm_nonneg _) (by decide),
    norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right]
  constructor
  · intro h
    apply (mul_eq_zero.mp (show t * ⟪a - b, x - y⟫ = 0 by linarith)).resolve_left ht
  · intro h
    simp [h]

-- Perturb a generic midpoint in opposite directions along an infinitesimal flex.
private theorem flex_complete {V : Type*} [Finite V] {d : ℕ} {G : SimpleGraph V}
    (hG : IsGenericallyGloballyRigid d G) {p : V → E d} (hp : IsGenericConfiguration p)
    (v : V → E d) (hv : ∀ i j, G.Adj i j → ⟪p i - p j, v i - v j⟫ = 0) :
    ∀ i j, ⟪p i - p j, v i - v j⟫ = 0 := by
  obtain ⟨t, ht, hgen⟩ := generic_on_line hp fun ij ↦ v ij.1 ij.2
  have hplus : IsGenericConfiguration (fun i ↦ p i + t • v i) := by
    simpa [IsGenericConfiguration] using hgen
  have hcong := hG _ hplus (fun i ↦ p i - t • v i) fun {i j} hij ↦
    (symmetric_dist _ _ _ _ t ht).2 (hv i j hij)
  exact fun i j ↦ (symmetric_dist _ _ _ _ t ht).1 (congruent_iff_dist_eq.mp hcong i j)

private theorem zero_of_span {ι : Type*} {d : ℕ} {p : ι → E d}
    (hspan : affineSpan ℝ (Set.range p) = ⊤) {x v : E d} (h : ∀ i, ⟪x - p i, v⟫ = 0) :
    v = 0 := by
  have hconst (z : E d) : ⟪z, v⟫ = ⟪x, v⟫ := by
    have hz : z ∈ affineSpan ℝ (Set.range p) := by rw [hspan]; trivial
    refine affineSpan_induction (p := fun z ↦ ⟪z, v⟫ = ⟪x, v⟫) hz ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact (sub_eq_zero.mp <| (inner_sub_left ..).symm.trans (h i)).symm
    · intro c u w b hu hw hb
      simp [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left, inner_sub_left,
        hu, hw, hb]
  exact inner_self_eq_zero.mp ((hconst v).trans (by simpa using (hconst 0).symm))

private noncomputable def innerAt {V : Type*} {d : ℕ} (z : E d) (i : V) :
    (V → E d) →ₗ[ℝ] ℝ := (innerSL ℝ z).toLinearMap.comp (LinearMap.proj i)

private noncomputable def edgeForm {V : Type*} {d : ℕ} (p : V → E d) :
    Sym2 V → (V → E d) →ₗ[ℝ] ℝ := Sym2.lift
  ⟨fun i j ↦ innerAt (p i - p j) i - innerAt (p i - p j) j, by
    intro i j
    ext v
    change ⟪p i - p j, v i⟫ - ⟪p i - p j, v j⟫ = ⟪p j - p i, v j⟫ - ⟪p j - p i, v i⟫
    simp only [inner_sub_left]
    ring⟩

private theorem edgeForm_apply {V : Type*} {d : ℕ} (p v : V → E d) (i j : V) :
    edgeForm p s(i, j) v = ⟪p i - p j, v i - v j⟫ := by
  change ⟪p i - p j, v i⟫ - ⟪p i - p j, v j⟫ = _
  rw [inner_sub_right]

-- One scalar pin per unordered pair of simplex vertices removes the rigid motions.
private theorem pins_determine {V : Type*} {d : ℕ} {p v : V → E d}
    (f : Fin (d + 1) → V) (hs : affineSpan ℝ (Set.range (p ∘ f)) = ⊤)
    (h : ∀ i j, ⟪p i - p j, v i - v j⟫ = 0)
    (hp : ∀ i j, i < j → ⟪p (f i) - p (f j), v (f i)⟫ = 0) : v = 0 := by
  have ha (i : Fin (d + 1)) : v (f i) = 0 := by
    apply zero_of_span hs (x := p (f i))
    intro j
    change ⟪p (f i) - p (f j), v (f i)⟫ = 0
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hp i j hij
    · simp
    · have H := h (f j) (f i)
      rw [inner_sub_right, hp j i hji, zero_sub, neg_eq_zero] at H
      rw [← neg_sub (p (f j)), inner_neg_left, H, neg_zero]
  funext i
  apply zero_of_span hs (x := p i)
  intro j
  simpa [ha] using h i (f j)

private theorem rank_of_flex {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → E d) (f : Fin (d + 1) → V)
    (hs : affineSpan ℝ (Set.range (p ∘ f)) = ⊤)
    (hflex : ∀ v : V → E d, (∀ i j, G.Adj i j → ⟪p i - p j, v i - v j⟫ = 0) →
      ∀ i j, ⟪p i - p j, v i - v j⟫ = 0) :
    d * Fintype.card V ≤ G.edgeFinset.card + (d + 1).choose 2 ∧
    (d * Fintype.card V = G.edgeFinset.card + (d + 1).choose 2 →
      Function.Surjective (fun (v : V → E d) (e : G.edgeFinset) ↦ edgeForm p e.1 v)) := by
  classical
  let I := {a : Fin (d + 1) × Fin (d + 1) // a.1 < a.2}
  let L : (V → E d) →ₗ[ℝ] ((G.edgeFinset → ℝ) × (I → ℝ)) :=
    (LinearMap.pi fun e : G.edgeFinset ↦ edgeForm p e.1).prod
      (LinearMap.pi fun a : I ↦ innerAt (p (f a.1.1) - p (f a.1.2)) (f a.1.1))
  have hinj : Function.Injective L := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    refine LinearMap.ker_eq_bot'.mpr fun v hv ↦ ?_
    refine pins_determine f hs (hflex v ?_) ?_
    · intro i j hij
      let e : G.edgeFinset := ⟨s(i, j), G.mem_edgeFinset.mpr hij⟩
      have he := congrArg (fun z : (G.edgeFinset → ℝ) × (I → ℝ) ↦ z.1 e) hv
      exact (edgeForm_apply p v i j).symm.trans he
    · intro i j hij
      exact congrArg (fun z : (G.edgeFinset → ℝ) × (I → ℝ) ↦ z.2 ⟨(i, j), hij⟩) hv
  have hi : Fintype.card I = (d + 1).choose 2 := by
    dsimp only [I]
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  have dom : Module.finrank ℝ (V → E d) = d * Fintype.card V := by
    rw [Module.finrank_pi_fintype]
    simp [E, Nat.mul_comm]
  have cod : Module.finrank ℝ ((G.edgeFinset → ℝ) × (I → ℝ)) =
      G.edgeFinset.card + (d + 1).choose 2 := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, hi, Fintype.card_coe]
  refine ⟨dom ▸ cod ▸ LinearMap.finrank_le_finrank_of_injective hinj, ?_⟩
  intro he y
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (dom.trans (he.trans cod.symm))).mp hinj
  obtain ⟨v, hv⟩ := hsur (y, 0)
  exact ⟨v, congrArg Prod.fst hv⟩

private theorem weak_count {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : d + 1 ≤ Fintype.card V) (hG : IsGenericallyGloballyRigid d G) :
    d * Fintype.card V ≤ G.edgeFinset.card + (d + 1).choose 2 := by
  obtain ⟨p, hp⟩ := exists_isGenericConfiguration (V := V) d
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (d + 1)) (β := V) (by simpa)
  exact (rank_of_flex G p f (affineSpan_eq_top_of_isGenericConfiguration hp f.injective)
    (flex_complete hG hp)).1

private noncomputable def measureEdges {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → E d) (e : G.edgeFinset) : ℝ :=
  dist (p e.val.out.1) (p e.val.out.2) ^ 2

private theorem fderiv_measureEdges {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (p v : V → E d) (e : G.edgeFinset) :
    fderiv ℝ (measureEdges G) p v e = 2 * edgeForm p e.1 v := by
  let L (i j : V) : (V → E d) →L[ℝ] E d :=
    (ContinuousLinearMap.proj i : (V → E d) →L[ℝ] E d) -
      (ContinuousLinearMap.proj j : (V → E d) →L[ℝ] E d)
  let F (a : G.edgeFinset) :=
    (2 • innerSL ℝ (L a.val.out.1 a.val.out.2 p)).comp (L a.val.out.1 a.val.out.2)
  have hf : HasFDerivAt (measureEdges G) (ContinuousLinearMap.pi F) p := by
    apply hasFDerivAt_pi.mpr
    intro a
    convert! (hasStrictFDerivAt_norm_sq (L a.val.out.1 a.val.out.2 p)).hasFDerivAt.comp p
        (L a.val.out.1 a.val.out.2).hasFDerivAt using 1
  rw [hf.fderiv]
  change 2 • ⟪p e.val.out.1 - p e.val.out.2, v e.val.out.1 - v e.val.out.2⟫ = _
  rw [← edgeForm_apply, Sym2.mk_fst_out_snd_out, two_smul, two_mul]

private theorem surj_fderiv_of_equality {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : d + 1 ≤ Fintype.card V) (hG : IsGenericallyGloballyRigid d G)
    {p : V → E d} (hp : IsGenericConfiguration p)
    (he : d * Fintype.card V = G.edgeFinset.card + (d + 1).choose 2) :
    Function.Surjective (fderiv ℝ (measureEdges G) p) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (d + 1)) (β := V) (by simpa)
  have hr := (rank_of_flex G p f (affineSpan_eq_top_of_isGenericConfiguration hp f.injective)
    (flex_complete hG hp)).2 he
  intro y
  obtain ⟨v, hv⟩ := hr (fun e ↦ y e / 2)
  refine ⟨v, funext fun e ↦ ?_⟩
  rw [fderiv_measureEdges, show edgeForm p e.val v = y e / 2 from congrFun hv e]
  ring

open Set Filter MeasureTheory MathlibExt.Geometry.Rigidity
open scoped Topology ContDiff

private theorem generics_residual (V : Type*) [Finite V] (d : ℕ) :
    ∀ᶠ p : V → EuclideanSpace ℝ (Fin d) in residual _, IsGenericConfiguration p := by
  let ftV := Fintype.ofFinite V
  classical
  let X := V → EuclideanSpace ℝ (Fin d)
  let c (p : X) (i : V × Fin d) : ℝ := p i.1 i.2
  obtain ⟨p₀, hp₀⟩ := exists_isGenericConfiguration (V := V) d
  have each (f : {f : MvPolynomial (V × Fin d) ℚ // f ≠ 0}) :
      ∀ᶠ p in residual X, MvPolynomial.aeval (c p) f.1 ≠ 0 := by
    let g (p : X) : ℝ := MvPolynomial.aeval (c p) f.1
    have hcg (x : X) : AnalyticAt ℝ g x := by
      let P := MvPolynomial.map (algebraMap ℚ ℝ) f.1
      change AnalyticAt ℝ (fun p : X ↦ MvPolynomial.aeval (c p) f.1) x
      simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
      exact (AnalyticOnNhd.eval_continuousLinearMap'
        (fun i : V × Fin d ↦ (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i.2).comp
          (ContinuousLinearMap.proj i.1 : X →L[ℝ] EuclideanSpace ℝ (Fin d))) P) x (mem_univ _)
    have hcont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hcg x).continuousAt
    apply residual_of_dense_open (isOpen_ne_fun hcont continuous_const)
    apply dense_iff_inter_open.mpr
    intro U ho hne
    by_contra hempty
    obtain ⟨x, hx⟩ := hne
    have hg0 : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [ho.mem_nhds hx] with y hy
      by_contra hn
      exact hempty ⟨y, hy, hn⟩
    have hz := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := g) (U := Set.univ) (fun y _ ↦ hcg y) isPreconnected_univ (mem_univ x) hg0
    exact f.2 (hp₀.eq_zero_of_aeval_eq_zero _ (hz (mem_univ p₀)))
  filter_upwards [eventually_countable_forall.mpr each] with p hp
  apply algebraicIndependent_iff.mpr
  intro f hf
  exact by_contradiction fun h ↦ hp ⟨f, h⟩ hf

private theorem generic_regular_value {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsAddHaarMeasure]
    (S : Set X) (hs : S ∈ residual X) (F : X → Y) (hF : ContDiff ℝ ∞ F)
    (hsub : ∀ x ∈ S, Function.Surjective (fderiv ℝ F x)) :
    ∃ x ∈ S, ∀ z, F z = F x → Function.Surjective (fderiv ℝ F z) := by
  classical
  let C := {x : X | ¬Function.Surjective (fderiv ℝ F x)}
  have hclosed : IsClosed C := (ContinuousLinearMap.isOpen_surjective.preimage
    (hF.continuous_fderiv (by simp))).isClosed_compl
  have hσ := (isSigmaCompact_univ.of_isClosed_subset hclosed (subset_univ _)).image hF.continuous
  obtain ⟨K, hK, hcov⟩ := hσ
  have hnull : μ (F '' C) = 0 := by
    simpa [C] using MathlibExt.Geometry.Manifold.SardWanted.sard_euclidean_open X Y μ
      univ isOpen_univ F hF.contDiffOn
  have havoid (n : ℕ) : ∀ᶠ x in residual X, F x ∉ K n := by
    apply residual_of_dense_open (((hK n).isClosed.preimage hF.continuous).isOpen_compl)
    apply dense_iff_inter_open.mpr
    intro U ho hne
    obtain ⟨x, hxU, hxS⟩ := (dense_of_mem_residual hs).inter_open_nonempty U ho hne
    have hop := (hF.hasStrictFDerivAt (x := x) (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (hsub x hxS))
    by_contra hempty
    have hFK : K n ∈ map F (𝓝 x) := by
      apply mem_of_superset (ho.mem_nhds hxU)
      intro z hz
      by_contra hc
      exact hempty ⟨z, hz, hc⟩
    rw [hop] at hFK
    have hk0 : μ (K n) = 0 := measure_mono_null (hcov ▸ subset_iUnion K n) hnull
    exact (μ.measure_pos_of_mem_nhds hFK).ne' hk0
  have hs' : ∀ᶠ x in residual X, x ∈ S := hs
  have hex : {x | x ∈ S ∧ ∀ n, F x ∉ K n} ∈ residual X :=
    hs'.and (eventually_countable_forall.mpr havoid)
  obtain ⟨x, hxS, hx⟩ := (dense_of_mem_residual hex).nonempty
  refine ⟨x, hxS, fun z hz ↦ ?_⟩
  by_contra hn
  have hmem : F x ∈ ⋃ n, K n := hcov ▸ ⟨z, hn, hz⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
  exact hx n hn

section
open Submodule
-- The first variation of a Gram matrix is determined by the rows at spanning anchors.
private theorem gram_zero {I A : Type*} [Finite A] {d : ℕ} (x u : I → E d) (a : A → I)
    (hspan : ∀ i, x i ∈ span ℝ (range (x ∘ a)))
    (h : ∀ k j, ⟪x (a k), u j⟫ + ⟪x j, u (a k)⟫ = 0) (i j : I) :
    ⟪x i, u j⟫ + ⟪x j, u i⟫ = 0 := by
  let ftA := Fintype.ofFinite A
  classical
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (R := ℝ)).mp (hspan i)
  change ∑ k, c k • x (a k) = x i at hc
  let b := ∑ k, c k • u (a k)
  have he (l : I) : ⟪x i, u l⟫ + ⟪x l, b⟫ = 0 := by
    rw [← hc, sum_inner, show ⟪x l, b⟫ = ∑ k, ⟪x l, c k • u (a k)⟫ from inner_sum ..,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_add, h k l, mul_zero]
  have hz : ∀ z ∈ span ℝ (range (x ∘ a)), ⟪z, u i⟫ = ⟪z, b⟫ := by
    intro z hz
    induction hz using span_induction with
    | mem w hw => obtain ⟨k, rfl⟩ := hw; exact by dsimp; linarith [he (a k), h k i]
    | zero => simp
    | add _ _ _ _ hu hv => simp [inner_add_left, hu, hv]
    | smul c _ _ hu => simp [real_inner_smul_left, hu]
  rw [hz _ (hspan j)]
  exact he j

private noncomputable def gramForm {V : Type*} {d : ℕ} (x : V → E d) (a i j : V) :
    (V → E d) →ₗ[ℝ] ℝ :=
  let pr (k : V) : (V → E d) →ₗ[ℝ] E d := LinearMap.proj k
  ((innerSL ℝ (x i)).toLinearMap.comp (pr j - pr a)) +
    ((innerSL ℝ (x j)).toLinearMap.comp (pr i - pr a))

private noncomputable def anchorForm {V : Type*} {d : ℕ} (x : V → E d) (a : V) (T : Finset V) :
    Sym2 T → (V → E d) →ₗ[ℝ] ℝ := Sym2.lift ⟨fun i j ↦ gramForm x a i j, by
      intro i j
      simp only [gramForm, add_comm]⟩

private theorem anchor_rank {V : Type*} [Fintype V] {d : ℕ} (x : V → E d) (a : V)
    (ha : x a = 0) (T : Finset V) (hat : a ∉ T)
    (hs : ∀ i, x i ∈ span ℝ (range fun t : T ↦ x t))
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (L : (V → E d) →ₗ[ℝ] Y) (hL : Function.Surjective L)
    (hg : ∀ v : V → E d, (∀ i j, gramForm x a i j v = 0) → L v = 0) :
    Module.finrank ℝ Y ≤ (T.card + 1).choose 2 + T.card * (Fintype.card V - (T.card + 1)) := by
  classical
  let B := (insert a T)ᶜ
  let P : (V → E d) →ₗ[ℝ] ((Sym2 T → ℝ) × ((T × ↥B) → ℝ)) :=
    (LinearMap.pi (anchorForm x a T)).prod (LinearMap.pi fun z ↦ gramForm x a z.1 z.2)
  have hker : LinearMap.ker P ≤ LinearMap.ker L := by
    intro v hv
    change P v = 0 at hv
    apply hg v
    intro i j
    apply gram_zero x (fun k ↦ v k - v a) (fun k : T ↦ k) hs _ i j
    intro k j
    by_cases hj : j = a
    · simp [hj, ha]
    by_cases hT : j ∈ T
    · exact congrArg (fun z : (Sym2 T → ℝ) × ((T × ↥B) → ℝ) ↦ z.1 s(k, ⟨j, hT⟩)) hv
    · have hB : j ∈ B := by simp [B, hj, hT]
      exact congrArg (fun z : (Sym2 T → ℝ) × ((T × ↥B) → ℝ) ↦ z.2 (k, ⟨j, hB⟩)) hv
  have hp := P.finrank_range_add_finrank_ker
  have hl := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top] at hl
  have hn := Submodule.finrank_mono hker
  have hi := Submodule.finrank_le (LinearMap.range P)
  have hcod : Module.finrank ℝ ((Sym2 T → ℝ) × ((T × ↥B) → ℝ)) =
      (T.card + 1).choose 2 + T.card * (Fintype.card V - (T.card + 1)) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Sym2.card,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Finset.card_compl,
      Finset.card_insert_of_notMem hat]
  omega

private theorem flat_anchors {V : Type*} [Fintype V] {d : ℕ} (x : V → E d) (a : V)
    (ha : x a = 0) (hflat : span ℝ (range x) ≠ ⊤) (hV : d + 1 ≤ Fintype.card V) :
    ∃ T : Finset V, a ∉ T ∧ T.card = d - 1 ∧
      ∀ i, x i ∈ span ℝ (range fun t : T ↦ x t) := by
  classical
  let U : Finset V := Finset.univ.erase a
  obtain ⟨S, hSU, _, hsp, hlin⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ x) (empty_subset (U : Set V))
  have hmono : span ℝ (range fun t : S ↦ x t) ≤ span ℝ (range x) := by
    apply span_mono
    rintro _ ⟨t, rfl⟩
    exact ⟨t.val, rfl⟩
  have hdim := Submodule.finrank_mono hmono
  rw [finrank_span_eq_card hlin] at hdim
  have hlt := Submodule.finrank_lt hflat
  have hn : S.toFinset.card ≤ d - 1 := by
    have hh : Fintype.card S < d := hdim.trans_lt (by simpa [E] using hlt)
    rw [Set.toFinset_card]
    omega
  have hA : U.card = Fintype.card V - 1 := by simp [U]
  obtain ⟨T, hST, hTU, hT⟩ := Finset.exists_subsuperset_card_eq
    (show S.toFinset ⊆ U from fun i hi ↦ hSU (by simpa using hi)) hn (by omega : d - 1 ≤ U.card)
  refine ⟨T, fun h ↦ (Finset.mem_erase.mp (hTU h)).1 rfl, hT, fun i ↦ ?_⟩
  by_cases hi : i = a
  · simp [hi, ha]
  have H := hsp (mem_image_of_mem x (show i ∈ (U : Set V) by simp [U, hi]))
  apply span_mono (s := x '' S) _ H
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨⟨t, hST (by simpa using ht)⟩, rfl⟩

private theorem gram_zero_edge {V : Type*} {d : ℕ} (p v : V → E d) (a i j : V)
    (h : ∀ i j, gramForm (fun k ↦ p k - p a) a i j v = 0) :
    ⟪p i - p j, v i - v j⟫ = 0 := by
  have H (i j : V) : ⟪p i - p a, v j - v a⟫ + ⟪p j - p a, v i - v a⟫ = 0 := h i j
  simp only [inner_sub_left, inner_sub_right] at H ⊢
  linarith [H i i, H j j, H i j]

private theorem spanning_regular {V : Type*} [Fintype V] {d : ℕ} (H : SimpleGraph V)
    [DecidableRel H.Adj] (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V)
    (hcount : H.edgeFinset.card + 1 + (d + 1).choose 2 = d * Fintype.card V)
    (q : V → E d) (hreg : Function.Surjective (fderiv ℝ (measureEdges H) q)) (a : V) :
    span ℝ (range fun i ↦ q i - q a) = ⊤ := by
  classical
  by_contra hflat
  obtain ⟨T, hat, hT, hspan⟩ := flat_anchors (fun i ↦ q i - q a) a (sub_self _) hflat (by omega)
  have bound := anchor_rank (fun i ↦ q i - q a) a (sub_self _) T hat hspan
    (fderiv ℝ (measureEdges H) q).toLinearMap hreg (by
      intro v hv
      funext e
      rw [ContinuousLinearMap.coe_coe, fderiv_measureEdges]
      have hz := gram_zero_edge q v a e.val.out.1 e.val.out.2 hv
      rw [← edgeForm_apply, Sym2.mk_fst_out_snd_out] at hz
      simp [hz])
  rw [Module.finrank_pi, Fintype.card_coe, hT] at bound
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hV hcount bound
  have hh₁ := Nat.add_one_mul_choose_eq r 1
  have hh₂ := Nat.add_one_mul_choose_eq (r + 1) 1
  simp only [Nat.choose_one_right] at hh₁ hh₂
  have hN : Fintype.card V - (r + 1) + (r + 1) = Fintype.card V := by omega
  nlinarith [congrArg (r * ·) hN]

private theorem anchors_of_span {V : Type*} [Finite V] {d : ℕ} (p : V → E d) (a : V)
    (hs : span ℝ (range fun i ↦ p i - p a) = ⊤) :
    ∃ f : Fin (d + 1) → V, affineSpan ℝ (range (p ∘ f)) = ⊤ := by
  let ftV := Fintype.ofFinite V
  classical
  have htop : affineSpan ℝ (range p) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (E d) (E d)
        (s := range p) ⟨p a, a, rfl⟩,
      vectorSpan_range_eq_span_range_vsub_right ℝ p a]
    exact hs
  obtain ⟨t, ht, hts, hti, -⟩ := exists_affineIndependent_of_finiteDimensional ℝ (E d) (range p)
  have hfin : Finite t := ((finite_range p).subset ht).to_subtype
  let ft := Fintype.ofFinite t
  have htsp : affineSpan ℝ (range ((↑) : t → E d)) = ⊤ := by rwa [Subtype.range_coe, hts]
  have hcard : Fintype.card t = d + 1 := by
    simpa [E] using hti.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp htsp
  let e := (Fintype.equivFinOfCardEq hcard).symm
  choose f hf using (fun i : t ↦ ht i.property)
  refine ⟨f ∘ e, ?_⟩
  have hr : range (p ∘ (f ∘ e)) = t := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩; simp [Function.comp_def, hf]
    · intro hz
      refine ⟨e.symm ⟨z, hz⟩, ?_⟩
      simp [Function.comp_def, hf]
  rw [hr, hts, htop]

private noncomputable def distSq {V : Type*} {d : ℕ} (i j : V) (p : V → E d) : ℝ :=
  dist (p i) (p j) ^ 2

private theorem smooth_distSq {V : Type*} [Fintype V] {d : ℕ} (i j : V) :
    ContDiff ℝ ∞ (distSq (d := d) i j) := by
  change ContDiff ℝ ∞ (fun p : V → E d ↦ dist (p i) (p j) ^ 2)
  simp only [dist_eq_norm]
  exact ((contDiff_apply ℝ (fun _ : V ↦ E d) _).sub (contDiff_apply ℝ _ _)).norm_sq ℝ

private theorem fderiv_distSq {V : Type*} [Finite V] {d : ℕ} (p v : V → E d) (i j : V) :
    fderiv ℝ (distSq i j) p v = 2 * ⟪p i - p j, v i - v j⟫ := by
  let ftV := Fintype.ofFinite V
  let L : (V → E d) →L[ℝ] E d := (ContinuousLinearMap.proj i : (V → E d) →L[ℝ] E d) -
    (ContinuousLinearMap.proj j : (V → E d) →L[ℝ] E d)
  have hf : HasFDerivAt (distSq i j) ((2 • innerSL ℝ (L p)).comp L) p := by
    convert! (hasStrictFDerivAt_norm_sq (L p)).hasFDerivAt.comp p L.hasFDerivAt using 1
  rw [hf.fderiv]
  change 2 • ⟪p i - p j, v i - v j⟫ = _
  rw [two_smul, two_mul]

private theorem prod_surj_scalar {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (l : X →L[ℝ] Y) (r : X →L[ℝ] ℝ)
    (hl : Function.Surjective l) (w : X) (hw : l w = 0) (hr : r w ≠ 0) :
    Function.Surjective (l.prod r) := by
  rintro ⟨y, t⟩
  obtain ⟨v, hv⟩ := hl y
  refine ⟨v + ((t - r v) / r w) • w, Prod.ext ?_ ?_⟩
  · change l _ = y
    simp [hw, hv]
  · change r _ = t
    simp [smul_eq_mul, hr]

private theorem moving_pair {V : Type*} [Fintype V] {d : ℕ} (H : SimpleGraph V)
    [DecidableRel H.Adj] (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V)
    (hcount : H.edgeFinset.card + 1 + (d + 1).choose 2 = d * Fintype.card V)
    (q : V → E d) (hreg : Function.Surjective (fderiv ℝ (measureEdges H) q)) (a : V) :
    ∃ i j : V, Function.Surjective ((fderiv ℝ (measureEdges H) q).prod
      (fderiv ℝ (distSq i j) q)) := by
  classical
  by_contra! hn
  obtain ⟨f, hf⟩ := anchors_of_span q a (spanning_regular H hd hV hcount q hreg a)
  have h := (rank_of_flex H q f hf (by
    intro v hv i j
    by_contra hne
    apply hn i j <| prod_surj_scalar _ _ hreg v ?_ ?_
    · funext e
      rw [fderiv_measureEdges, ← Sym2.mk_fst_out_snd_out e.val, edgeForm_apply]
      have hadj := H.mem_edgeFinset.mp e.property
      rw [← Sym2.mk_fst_out_snd_out e.val] at hadj
      simp [hv _ _ hadj]
    · rw [fderiv_distSq]; exact mul_ne_zero (by norm_num) hne)).1
  omega

end

-- Translate one component onto another vertex to detect disconnection.
private theorem preconnected_generic {V : Type*} {d : ℕ} (G : SimpleGraph V) (p : V → E d)
    (hp : IsGenericConfiguration p) (hg : IsGloballyRigid G p) (k : Fin d) : G.Preconnected := by
  classical
  intro u v
  by_contra hn
  let q := fun i ↦ if G.Reachable u i then p i + (p v - p u) else p i
  have heq : IsEquivalentFramework G p q := by
    intro i j hij
    have hiff : G.Reachable u i ↔ G.Reachable u j :=
      ⟨fun h ↦ h.trans hij.reachable, fun h ↦ h.trans hij.symm.reachable⟩
    by_cases h : G.Reachable u i
    · simp [q, h, hiff.mp h]
    · simp [q, h, mt hiff.mpr h]
  have h := congruent_iff_dist_eq.mp (hg q heq) u v
  have hpuv : p u = p v := dist_eq_zero.mp (by simpa [q, hn, add_comm] using h.symm)
  have huv : u = v := congrArg Prod.fst (hp.injective (a₁ := (u, k)) (a₂ := (v, k))
    (congrArg (fun z : E d ↦ z k) hpuv))
  exact hn (huv ▸ SimpleGraph.Reachable.rfl)

private theorem walk_bound {V P : Type*} [MetricSpace P] {G : SimpleGraph V} (p : V → P)
    {a b : V} (w : G.Walk a b) : ∃ R : ℝ, ∀ q : V → P,
      (∀ i j, G.Adj i j → dist (q i) (q j) ≤ dist (p i) (p j)) → dist (q a) (q b) ≤ R := by
  induction w with
  | nil => exact ⟨0, fun q _ ↦ (dist_self _).le⟩
  | @cons a i b hai _ ih =>
    obtain ⟨R, hR⟩ := ih
    exact ⟨dist (p a) (p i) + R, fun q hq ↦ (dist_triangle (q a) (q i) (q b)).trans
      (add_le_add (hq a i hai) (hR q hq))⟩

open Set Filter TopologicalSpace
open scoped Topology ContDiff

-- Avoid the boundaries of images of basic open sets to retain density on the fiber.
private theorem residual_fiber_dense {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : X → Y) (hF : ContDiff ℝ ∞ F) (S : Set X) (hs : S ∈ residual X)
    (hsub : ∀ x ∈ S, Function.Surjective (fderiv ℝ F x)) :
    ∀ᶠ x in residual X, (∀ z, F z = F x → Function.Surjective (fderiv ℝ F z)) →
      Dense {z : {z : X // F z = F x} | z.val ∈ S} := by
  classical
  let R := {x : X | Function.Surjective (fderiv ℝ F x)}
  have hopen : IsOpen R :=
    ContinuousLinearMap.isOpen_surjective.preimage (hF.continuous_fderiv (by simp))
  have hop (x) (hx : x ∈ R) : map F (𝓝 x) = 𝓝 (F x) :=
    (hF.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hx)
  have himg {U : Set X} (hU : IsOpen U) (hUR : U ⊆ R) : IsOpen (F '' U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← hop _ (hUR hx)]
    exact image_mem_map (hU.mem_nhds hx)
  have hp {W : Set Y} (hW : IsOpen W) (hD : Dense W) : F ⁻¹' W ∈ residual X := by
    refine residual_of_dense_open (hW.preimage hF.continuous) (dense_iff_inter_open.mpr ?_)
    intro U hU hne
    obtain ⟨x, hx, hxS⟩ := (dense_of_mem_residual hs).inter_open_nonempty U hU hne
    let B := U ∩ R
    have hB : IsOpen (F '' B) := himg (hU.inter hopen) inter_subset_right
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := hD.inter_open_nonempty _ hB ⟨F x, x, ⟨hx, hsub x hxS⟩, rfl⟩
    exact ⟨z, hz.1, hy⟩
  obtain ⟨D, hDo, hDd, hDc, hDS⟩ := mem_residual_iff.mp hs
  have hCount : Countable D := hDc.to_subtype
  let W (b : countableBasis X) (s : D) := F '' ((b.val ∩ R) ∩ s.val)
  have hW (b : countableBasis X) (s : D) : IsOpen (W b s) :=
    himg (((isOpen_of_mem_countableBasis b.2).inter hopen).inter (hDo _ s.2))
      (fun _ h ↦ h.1.2)
  have hav (b : countableBasis X) (s : D) : ∀ᶠ x in residual X, F x ∉ frontier (W b s) := by
    apply hp isClosed_frontier.isOpen_compl
    apply interior_eq_empty_iff_dense_compl.mp
    rw [← frontier_compl]
    exact interior_frontier (hW b s).isClosed_compl
  have all := eventually_countable_forall.mpr (fun b ↦ eventually_countable_forall.mpr (hav b))
  filter_upwards [all] with x hx
  intro hr
  let Z := {z : X // F z = F x}
  have hzClosed : IsClosed {z : X | F z = F x} := isClosed_eq hF.continuous continuous_const
  have hComplete : CompleteSpace Z := hzClosed.completeSpace_coe
  have each (s : D) : ∀ᶠ z : Z in residual Z, z.val ∈ s.val := by
    apply residual_of_dense_open ((hDo _ s.2).preimage continuous_subtype_val)
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨A, hA, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨z, hz⟩ := hne
    obtain ⟨b, hb, hzb, hbA⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hz hA
    let B : countableBasis X := ⟨b, hb⟩
    have hzBR : z.val ∈ b ∩ R := ⟨hzb, hr _ z.property⟩
    have hzcl : z.val ∈ closure ((b ∩ R) ∩ s.val) := by
      apply mem_closure_iff.mpr
      intro J hJ hzJ
      obtain ⟨j, ⟨hjA, hjB⟩, hjs⟩ := (hDd _ s.2).inter_open_nonempty (J ∩ (b ∩ R))
        (hJ.inter ((isOpen_of_mem_countableBasis hb).inter hopen)) ⟨_, hzJ, hzBR⟩
      exact ⟨j, hjA, hjB, hjs⟩
    have hycl : F x ∈ closure (W B s) :=
      z.property ▸ image_closure_subset_closure_image hF.continuous ⟨_, hzcl, rfl⟩
    have hy : F x ∈ W B s := by
      by_contra h
      exact hx B s ⟨hycl, fun hi ↦ h (interior_subset hi)⟩
    obtain ⟨z', ⟨⟨hz'b, _⟩, hz's⟩, hz'⟩ := hy
    exact ⟨⟨z', hz'⟩, hbA hz'b, hz's⟩
  have hfinal : ∀ᶠ z : Z in residual Z, z.val ∈ S := by
    filter_upwards [eventually_countable_forall.mpr each] with z hz
    exact hDS fun s hs ↦ hz ⟨s, hs⟩
  exact dense_of_mem_residual hfinal

private theorem fiber_side {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X → Y) {h : X → ℝ} (hh : Continuous h) {a : X} {S : Set X}
    (hD : Dense {z : {z : X // g z = g a} | z.val ∈ S})
    (hop : map (fun z ↦ (g z, h z)) (𝓝 a) = 𝓝 (g a, h a))
    (U : Set X) (hu : IsOpen U) (ha : a ∈ U) (side : Set ℝ) (hs : IsOpen side)
    (hc : h a ∈ closure side) : ∃ z ∈ U, g z = g a ∧ z ∈ S ∧ h z ∈ side := by
  let A := fun z ↦ (g z, h z)
  have him : A '' U ∈ 𝓝 (g a, h a) := hop ▸ image_mem_map (hu.mem_nhds ha)
  have hn : (fun t : ℝ ↦ (g a, t)) ⁻¹' (A '' U) ∈ 𝓝 (h a) :=
    (continuous_const.prodMk continuous_id).continuousAt him
  obtain ⟨t, ⟨z, hz, he⟩, ht⟩ := mem_closure_iff_nhds.mp hc _ hn
  have he₁ : g z = g a := congrArg Prod.fst he
  have he₂ : h z = t := congrArg Prod.snd he
  let Z := {z : X // g z = g a}
  have hopen : IsOpen {w : Z | w.val ∈ U ∧ h w.val ∈ side} :=
    (hu.preimage continuous_subtype_val).inter (hs.preimage (hh.comp continuous_subtype_val))
  obtain ⟨w, ⟨hwU, hwt⟩, hwS⟩ := hD.inter_open_nonempty _ hopen
    ⟨⟨z, he₁⟩, hz, he₂.symm ▸ ht⟩
  exact ⟨w, hwU, w.property, hwS, hwt⟩

-- On two sides of the chart at the minimum, equal values of φ need not have equal h.
private theorem fiber_min_contradiction {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {g : X → Y} {φ h : X → ℝ} (hφ : Continuous φ) (hh : Continuous h) (a : X)
    {A' : X →L[ℝ] Y × ℝ} (hA : HasStrictFDerivAt (fun z ↦ (g z, h z)) A' a)
    (hsA : Function.Surjective A') {S : Set X}
    (hD : Dense {z : {z : X // g z = g a} | z.val ∈ S})
    (hmin : ∀ z ∈ S, g z = g a → φ a ≤ φ z)
    (huniq : ∀ z ∈ S, ∀ w, g w = g z → φ w = φ z → h w = h z) : False := by
  have hCompleteX : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have hCompleteY : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  let A := fun z ↦ (g z, h z)
  have hsur : A'.range = ⊤ := LinearMap.range_eq_top.mpr hsA
  let e := hA.implicitToOpenPartialHomeomorph A A' hsur
  have heg (z : X) : (e z).1 = A z := hA.implicitToOpenPartialHomeomorph_fst hsur z
  have hmem : a ∈ e.source := hA.mem_implicitToOpenPartialHomeomorph_source hsur
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp e.open_target (e a) (e.map_source hmem)
  let B := Metric.ball (e a) δ
  have haB : e a ∈ B := Metric.mem_ball_self hδ
  let U := e.symm '' B
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hball
  have haU : a ∈ U := ⟨e a, haB, e.left_inv hmem⟩
  have hop := hA.map_nhds_eq_of_surj hsur
  obtain ⟨b, hbU, hgb, hbS, hb⟩ := fiber_side g hh hD hop U hU haU (Iio (h a)) isOpen_Iio
    (by simp)
  have hbig := lt_of_le_of_ne (hmin b hbS hgb) fun he ↦
    (show h b < h a from hb).ne' (huniq b hbS a hgb.symm he)
  obtain ⟨c, hcU, hgc, hcS, hc⟩ := fiber_side g hh hD hop {x | φ x < φ b}
    (isOpen_lt hφ continuous_const) hbig (Ioi (h a)) isOpen_Ioi (by simp)
  obtain ⟨pb, hpb, hpb'⟩ := hbU
  have heb : e b ∈ B := by rw [← hpb', e.right_inv (hball hpb)]; exact hpb
  have hbmem : b ∈ e.source := hpb' ▸ e.map_target (hball hpb)
  let L := AffineMap.lineMap (k := ℝ) (e a) (e b)
  have hL : Continuous L := by
    change Continuous (fun t : ℝ ↦ AffineMap.lineMap (e a) (e b) t)
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hLB (t : ℝ) (ht : t ∈ Icc 0 1) : L t ∈ B :=
    (convex_ball (e a) δ).lineMap_mem haB heb ht
  let w := fun t : ℝ ↦ e.symm (L t)
  have hwt : ContinuousOn w (Icc 0 1) :=
    e.continuousOn_symm.comp hL.continuousOn (fun t ht ↦ hball (hLB t ht))
  have hw0 : w 0 = a := by simp [w, L, e.left_inv hmem]
  have hw1 : w 1 = b := by simp [w, L, e.left_inv hbmem]
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one
    (hφ.continuousOn.comp hwt (mapsTo_univ ..))
    (show φ c ∈ Icc (φ (w 0)) (φ (w 1)) by rw [hw0, hw1]; exact ⟨hmin c hcS hgc, hcU.le⟩)
  have hcoords : A (w t) = (L t).1 := (heg (w t)).symm.trans
    (congrArg Prod.fst (e.right_inv (hball (hLB t ht))))
  have hgwt := congrArg Prod.fst hcoords
  have hhwt := congrArg Prod.snd hcoords
  change g (w t) = t • ((e b).1.1 - (e a).1.1) + (e a).1.1 at hgwt
  change h (w t) = t * ((e b).1.2 - (e a).1.2) + (e a).1.2 at hhwt
  simp only [heg, A, hgb, sub_self, smul_zero, zero_add] at hgwt
  simp only [heg, A] at hhwt
  have hEq := huniq c hcS (w t) (hgwt.trans hgc.symm) heq
  change h b < h a at hb
  change h a < h c at hc
  linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr hb.le)]

private theorem smooth_measureEdges {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] : ContDiff ℝ ∞ (measureEdges (d := d) G) :=
  contDiff_pi.mpr fun _ ↦ smooth_distSq _ _

private theorem derivative_subgraph {V : Type*} [Fintype V] {d : ℕ} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) {p : V → E d}
    (hs : Function.Surjective (fderiv ℝ (measureEdges G) p)) :
    Function.Surjective (fderiv ℝ (measureEdges H) p) := by
  classical
  intro y
  let z (e : G.edgeFinset) : ℝ := if he : e.val ∈ H.edgeFinset then y ⟨e, he⟩ else 0
  obtain ⟨v, hv⟩ := hs z
  refine ⟨v, funext fun e ↦ ?_⟩
  let a : G.edgeFinset := ⟨e.val, SimpleGraph.edgeFinset_mono hHG e.property⟩
  have ha := congrFun hv a
  rw [fderiv_measureEdges] at ha ⊢
  simpa only [a, z, dite_eq_left e.property] using ha

private theorem measureEdges_eq_iff {V : Type*} [Fintype V] {d : ℕ} (H : SimpleGraph V)
    [DecidableRel H.Adj] (p q : V → E d) :
    measureEdges H q = measureEdges H p ↔ IsEquivalentFramework H p q := by
  constructor
  · intro h i j hij
    let e : H.edgeFinset := ⟨s(i, j), H.mem_edgeFinset.mpr hij⟩
    have he := congrFun h e
    change dist (q e.val.out.1) (q e.val.out.2) ^ 2 = dist (p e.val.out.1) (p e.val.out.2) ^ 2 at he
    apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e.val :
      s(e.val.out.1, e.val.out.2) = s(i, j)) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simpa only [ha, hb] using he
    · simpa only [ha, hb, dist_comm (q j), dist_comm (p j)] using he
  · intro h
    funext e
    have ha := H.mem_edgeFinset.mp e.property
    rw [← Sym2.mk_fst_out_snd_out e.val] at ha
    exact congrArg (· ^ 2) (h ha)

private theorem exists_good_fiber {V : Type*} [Fintype V] {d : ℕ} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hV : d + 1 ≤ Fintype.card V) (hg : IsGenericallyGloballyRigid d G)
    (he : d * Fintype.card V = G.edgeFinset.card + (d + 1).choose 2) :
    ∃ p : V → E d, (∀ z : V → E d, measureEdges H z = measureEdges H p →
      Function.Surjective (fderiv ℝ (measureEdges H) z)) ∧
      Dense {z : {z : V → E d // measureEdges H z = measureEdges H p} |
        IsGenericConfiguration z.val} := by
  let S := {z : V → E d | IsGenericConfiguration z}
  let F := measureEdges (d := d) H
  have hS : S ∈ residual _ := generics_residual V d
  have hsub (x) (hx : x ∈ S) : Function.Surjective (fderiv ℝ F x) :=
    derivative_subgraph G H hHG (surj_fderiv_of_equality G hV hg hx he)
  have hfd := residual_fiber_dense F (smooth_measureEdges H) S hS hsub
  let D := {x : V → E d | (∀ z, F z = F x → Function.Surjective (fderiv ℝ F z)) →
    Dense {z : {z : V → E d // F z = F x} | z.val ∈ S}}
  obtain ⟨x, ⟨_, hx⟩, hr⟩ := generic_regular_value volume (S ∩ D) (inter_mem hS hfd)
    F (smooth_measureEdges H) (fun z hz ↦ hsub z hz.1)
  exact ⟨x, hr, hx hr⟩

-- A pinned sublevel set is compact: every edge length, including that of the omitted edge,
-- is bounded on it. No compactness assumption on the space of all configurations is needed.
private theorem exists_missing_min {V : Type*} [Finite V] {d : ℕ} (G : SimpleGraph V)
    (hconn : G.Preconnected) (u v : V) (p : V → E d) :
    let H := G.deleteEdges {s(u, v)}
    ∃ a : V → E d, IsEquivalentFramework H p a ∧ ∀ z,
      IsEquivalentFramework H p z → distSq u v a ≤ distSq u v z := by
  let ftV := Fintype.ofFinite V
  classical
  let H := G.deleteEdges {s(u, v)}
  let Z := {z : V → E d | z u = 0 ∧ measureEdges H z = measureEdges H p ∧
    dist (z u) (z v) ≤ dist (p u) (p v)}
  have shift (z : V → E d) (he : IsEquivalentFramework H p z)
      (hl : dist (z u) (z v) ≤ dist (p u) (p v)) : (fun i ↦ z i - z u) ∈ Z := by
    refine ⟨sub_self _, (measureEdges_eq_iff H _ _).mpr (fun {i j} hij ↦ ?_), ?_⟩
    · simpa using he hij
    · simpa using hl
  have href := shift p (fun {_ _} _ ↦ rfl) le_rfl
  have closedZ : IsClosed Z := by
    apply (isClosed_eq (continuous_apply u) continuous_const).inter
      ((isClosed_eq (smooth_measureEdges H).continuous continuous_const).inter
        (isClosed_le ((continuous_apply u).dist (continuous_apply v)) continuous_const))
  choose R hR using fun i ↦ walk_bound p (hconn i u).some
  have compactZ : IsCompact Z := by
    refine (isCompact_univ_pi fun i ↦ isCompact_closedBall 0 (R i)).of_isClosed_subset closedZ ?_
    intro z hz i _
    apply Metric.mem_closedBall.mpr
    rw [← hz.1]
    refine hR i z fun a b hab ↦ ?_
    by_cases h : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz.2.2
      · simpa [dist_comm] using hz.2.2
    · exact (((measureEdges_eq_iff H p z).mp hz.2.1) (SimpleGraph.deleteEdges_adj.mpr ⟨hab, h⟩)).le
  obtain ⟨a, ha, hm⟩ := compactZ.exists_isMinOn ⟨_, href⟩
    (smooth_distSq u v).continuous.continuousOn
  refine ⟨a, (measureEdges_eq_iff H p a).mp ha.2.1, fun z hz ↦ ?_⟩
  by_cases h : dist (z u) (z v) ≤ dist (p u) (p v)
  · simpa [distSq] using hm (shift z hz h)
  · exact pow_le_pow_left₀ dist_nonneg (ha.2.2.trans (not_le.mp h).le) 2

private theorem restore_edge {V : Type*} {d : ℕ} (G : SimpleGraph V) {u v : V}
    {p q : V → E d} (he : IsEquivalentFramework (G.deleteEdges {s(u, v)}) p q)
    (hl : distSq u v q = distSq u v p) : IsEquivalentFramework G p q := by
  have hd : dist (q u) (q v) = dist (p u) (p v) :=
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp hl
  intro i j hij
  by_cases h : s(i, j) = s(u, v)
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · simpa [dist_comm] using hd
  · exact he (SimpleGraph.deleteEdges_adj.mpr ⟨hij, h⟩)

private theorem count_contradiction {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V)
    (hg : IsGenericallyGloballyRigid d G)
    (he : d * Fintype.card V = G.edgeFinset.card + (d + 1).choose 2) : False := by
  classical
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨q, hq⟩ := exists_isGenericConfiguration (V := V) d
  have hconn := preconnected_generic G q hq (hg q hq) ⟨0, hd⟩
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) u
  have hpos := (G.degree_pos_iff_nonempty (v := u)).mpr
    ((hconn u w).nonempty_neighborSet_left hw.symm)
  obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp hpos
  let H := G.deleteEdges {s(u, v)}
  have hcount : H.edgeFinset.card + 1 + (d + 1).choose 2 = d * Fintype.card V := by
    have hm : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    have hset : H.edgeFinset = G.edgeFinset.erase s(u, v) := by
      ext e
      simp [H, SimpleGraph.edgeSet_deleteEdges, and_comm]
    rw [hset, Finset.card_erase_add_one hm, he]
  obtain ⟨p, hr, hD⟩ := exists_good_fiber G H (G.deleteEdges_le _) (by omega) hg he
  obtain ⟨a, ha, hm⟩ := exists_missing_min G hconn u v p
  have hap := (measureEdges_eq_iff H p a).mpr ha
  have hreg := hr a hap
  obtain ⟨i, j, hij⟩ := moving_pair H hd hV hcount a hreg u
  apply fiber_min_contradiction (φ := distSq u v) (h := distSq i j)
    (S := {z | IsGenericConfiguration z})
    (smooth_distSq u v).continuous (smooth_distSq i j).continuous a
    (((smooth_measureEdges H).hasStrictFDerivAt (by simp)).prodMk
      ((smooth_distSq i j).hasStrictFDerivAt (by simp))) hij
  · change Dense {z : {z : V → E d // measureEdges H z = measureEdges H a} |
      IsGenericConfiguration z.val}
    rw [hap]
    exact hD
  · intro z _ hz
    exact hm z ((measureEdges_eq_iff H p z).mp (hz.trans hap))
  · intro z hz w hw hφ
    have hc := hg z hz w (restore_edge G ((measureEdges_eq_iff H z w).mp hw) hφ)
    exact congrArg (· ^ 2) (congruent_iff_dist_eq.mp hc i j)

/-- **Edge count of generically globally rigid graphs.** Let `d ≥ 1` and let `G` be a graph on
a finite vertex type `V` with at least `d + 2` vertices. If `G` is generically globally
`d`-rigid, then `d |V| + 1 ≤ |E| + (d + 1).choose 2`, that is,
`|E| ≥ d |V| - (d + 1).choose 2 + 1`.

Source: B. Hendrickson, *Conditions for unique graph realizations*, SIAM J. Comput. **21**
(1992), 65–84, as stated in S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon,
arXiv:2407.10700 (2024), Lemma 4.4. -/
public theorem le_card_edgeFinset_add_choose_of_isGenericallyGloballyRigid
    {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 1 ≤ d)
    (hV : d + 2 ≤ Fintype.card V) (hG : IsGenericallyGloballyRigid d G) :
    d * Fintype.card V + 1 ≤ G.edgeFinset.card + (d + 1).choose 2 := by
  have h := weak_count G (by omega) hG
  by_contra! hn
  exact count_contradiction G hd hV hG (by omega)

end MathlibExt.Geometry.BarJointRigidityWanted
