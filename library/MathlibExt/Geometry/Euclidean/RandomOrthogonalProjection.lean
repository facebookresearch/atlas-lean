/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Distributions.ChiSquareRatio
import MathlibExt.Probability.Distributions.CochranIndependence
import MathlibExt.Probability.Distributions.CochranTheorem

/-!
# Distributional Johnson–Lindenstrauss lemma

Rotate by a random orthogonal frame, keep the first block of coordinates, and rescale.
Averaging over an independent standard Gaussian identifies the fraction of squared length
in that block with `X / (X + Y)` for independent chi-square variables `X` and `Y`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal InnerProductSpace

namespace RandomProjection

variable {k l : ℕ} {Ω : Type*} [MeasurableSpace Ω]

local notation "V" => EuclideanSpace ℝ (Fin k ⊕ Fin l)

/-- The first $k$ coordinates in the orthogonal frame $R$, multiplied by $\sqrt{(k+l)/k}$.
These are the coordinates of the orthogonal projection onto the span of the first $k$
frame vectors, with the same scaling. For $k=0$ the target is the zero space. -/
def project (R : V ≃ₗᵢ[ℝ] V) : V →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  Real.sqrt (((k : ℝ) + l) / k) •
    (LinearMap.fst ℝ _ _).comp
      (EuclideanSpace.sumEquivProd.toLinearMap.comp R.toLinearEquiv.toLinearMap)

/-- Evaluation of the random orthogonal transformation is jointly measurable, and composing
on the right by any fixed orthogonal transformation preserves its law. The law here records
the entire map with the product σ-algebra, not just its evaluation at each vector separately. -/
def IsUniform (μ : Measure Ω) (R : Ω → V ≃ₗᵢ[ℝ] V) : Prop :=
  Measurable (fun z : Ω × V => R z.1 z.2) ∧
  ∀ U : V ≃ₗᵢ[ℝ] V, μ.map (fun ω x => R ω (U x)) = μ.map (fun ω x => R ω x)

variable {μ : Measure Ω}
  {R : Ω → EuclideanSpace ℝ (Fin k ⊕ Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k ⊕ Fin l)}

private lemma eval_measurable (h : IsUniform μ R) (x : V) : Measurable fun ω => R ω x :=
  h.1.comp (measurable_id.prodMk measurable_const)

private lemma same_law (h : IsUniform μ R) {x y : V} (hxy : ‖x‖ = ‖y‖) :
    μ.map (fun ω => R ω x) = μ.map (fun ω => R ω y) := by
  let U := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have e := congrArg (Measure.map (fun f : V → V => f x)) (h.2 U)
  have hm : Measurable (fun f : V → V => f x) := measurable_pi_apply x
  rw [Measure.map_map hm (measurable_pi_iff.mpr fun z => eval_measurable h (U z)),
    Measure.map_map hm (measurable_pi_iff.mpr fun z => eval_measurable h z)] at e
  change μ.map (fun ω => R ω (U x)) = μ.map (fun ω => R ω x) at e
  have hu : U x = y := Submodule.reflection_sub hxy
  rw [hu] at e
  exact e.symm

private def axis (i : Fin k) : V :=
  EuclideanSpace.basisFun (Fin k ⊕ Fin l) ℝ (Sum.inl i)

private def plane (k l : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin k ⊕ Fin l)) :=
  Submodule.span ℝ (Set.range (axis (k := k) (l := l)))

private lemma axes_orthonormal : Orthonormal ℝ (axis (k := k) (l := l)) :=
  (EuclideanSpace.basisFun (Fin k ⊕ Fin l) ℝ).orthonormal.comp Sum.inl Sum.inl_injective

private lemma rank_plane : finrank ℝ (plane k l) = k := by
  rw [plane, finrank_span_eq_card axes_orthonormal.linearIndependent, Fintype.card_fin]

private lemma rank_perp : finrank ℝ (plane k l)ᗮ = l := by
  have h := (plane k l).finrank_add_finrank_orthogonal
  rw [rank_plane, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at h
  exact Nat.add_left_cancel h

private lemma norm_project_sq (U : V ≃ₗᵢ[ℝ] V) (x : V) :
    ‖project U x‖ ^ 2 = ((k : ℝ) + l) / k * ‖(plane k l).starProjection (U x)‖ ^ 2 := by
  let e := Basis.span (axes_orthonormal (k := k) (l := l)).linearIndependent
  have he : Orthonormal ℝ e := by
    have heq : ⇑e = fun i => (⟨axis i, Submodule.subset_span (Set.mem_range_self i)⟩ :
        plane k l) := funext (Basis.span_apply _)
    rw [heq]
    exact orthonormal_span axes_orthonormal
  let b : OrthonormalBasis (Fin k) ℝ (plane k l) := e.toOrthonormalBasis he
  have hcoords : project U x = Real.sqrt (((k : ℝ) + l) / k) •
      b.repr ((plane k l).orthogonalProjectionOnto (U x)) := by
    change Real.sqrt (((k : ℝ) + l) / k) • (EuclideanSpace.sumEquivProd (U x)).1 = _
    congr 1
    ext i
    rw [b.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    have hb : (b i : V) = axis i := by
      have hbe : ⇑b = ⇑e := Basis.coe_toOrthonormalBasis e he
      rw [hbe]
      exact Basis.coe_span_apply _ _
    rw [hb, axis, EuclideanSpace.basisFun_inner]
    rfl
  rw [hcoords, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity), b.repr.norm_map]
  rfl

private def fraction (x : V) : ℝ := ‖(plane k l).starProjection x‖ ^ 2 / ‖x‖ ^ 2

private lemma measurable_fraction : Measurable (fraction (k := k) (l := l)) := by
  unfold fraction
  fun_prop

private lemma independent_blocks {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E) :
    IndepFun (fun x => ‖K.starProjection x‖ ^ 2) (fun x => ‖Kᗮ.starProjection x‖ ^ 2)
      (stdGaussian E) := by
  let F : Bool → Submodule ℝ E := fun i => if i then Kᗮ else K
  have hF : Pairwise fun i j => F i ⟂ F j := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact Submodule.isOrtho_orthogonal_right K
    · exact Submodule.isOrtho_orthogonal_left K
    · exact (hij rfl).elim
  have h := (iIndepFun_norm_sq_starProjection_stdGaussian F hF).indepFun
    (show false ≠ true by decide)
  simpa only [F, Bool.false_eq_true, ↓reduceIte] using h

private lemma gaussian_fraction (hk : 0 < k) (hl : 0 < l) :
    (stdGaussian V).map fraction = ((chiSquareMeasure k).prod (chiSquareMeasure l)).map
      (fun z => z.1 / (z.1 + z.2)) := by
  let K := plane k l
  let X := fun x : V => ‖K.starProjection x‖ ^ 2
  let Y := fun x : V => ‖Kᗮ.starProjection x‖ ^ 2
  have hm : Measurable X := by unfold X; fun_prop
  have hn : Measurable Y := by unfold Y; fun_prop
  have hind : IndepFun X Y (stdGaussian V) := independent_blocks K
  have hX : (stdGaussian V).map X = chiSquareMeasure k := by
    simpa only [K, rank_plane] using stdGaussian_map_norm_sq_starProjection K
      (by simpa only [K, rank_plane] using hk)
  have hY : (stdGaussian V).map Y = chiSquareMeasure l := by
    simpa only [K, rank_perp] using stdGaussian_map_norm_sq_starProjection Kᗮ
      (by simpa only [K, rank_perp] using hl)
  have hXY := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hn.aemeasurable).mp hind
  rw [hX, hY] at hXY
  rw [← hXY, Measure.map_map (by fun_prop) (hm.prodMk hn)]
  congr 1
  funext x
  exact congrArg (fun z : ℝ => X x / z) (Submodule.norm_sq_eq_add_norm_sq_starProjection x K)

private lemma gaussian_ne_zero (hk : 0 < k) : ∀ᵐ x : V ∂stdGaussian V, x ≠ 0 := by
  have hx := stdGaussian_map_norm_sq_starProjection (plane k l) (by rwa [rank_plane])
  have hm : Measurable (fun x => ‖(plane k l).starProjection x‖ ^ 2) := by fun_prop
  have hn := congrArg (fun ν : Measure ℝ => ν {0}) hx
  rw [Measure.map_apply hm (measurableSet_singleton _), chiSquareMeasure_singleton] at hn
  apply ae_iff.mpr
  refine measure_mono_null (fun x hx => ?_) hn
  simp only [Set.mem_ofPred_eq, not_not] at hx
  simp [hx]

private lemma fraction_normalize (U : V ≃ₗᵢ[ℝ] V) (x : V) :
    ‖(plane k l).starProjection (U (‖x‖⁻¹ • x))‖ ^ 2 = fraction (U x) := by
  rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    inv_pow, fraction, U.norm_map, div_eq_mul_inv, mul_comm]

private lemma direction_law (h : IsUniform μ R) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    μ.map (fun ω => fraction (R ω x)) = μ.map (fun ω => fraction (R ω y)) := by
  let f := fun z : V => ‖(plane k l).starProjection z‖ ^ 2
  have hf : Measurable f := by unfold f; fun_prop
  have hxy := same_law h (x := ‖x‖⁻¹ • x) (y := ‖y‖⁻¹ • y)
    (by simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])
  have he := congrArg (Measure.map f) hxy
  rw [Measure.map_map hf (eval_measurable h _), Measure.map_map hf (eval_measurable h _)] at he
  simpa only [Function.comp_def, f, fraction_normalize] using he

variable [IsProbabilityMeasure μ]

-- Integrating over the frame first fixes the direction; integrating over the Gaussian first
-- removes the rotation. Only the Gaussian origin needs to be discarded.
private lemma frame_fraction (h : IsUniform μ R) (hk : 0 < k) {x : V} (hx : x ≠ 0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ {ω | fraction (R ω x) ∈ s} = (stdGaussian V).map fraction s := by
  let A : Set (Ω × V) := {z | fraction (R z.1 z.2) ∈ s}
  have hA : MeasurableSet A := (measurable_fraction.comp h.1) hs
  calc
    _ = (μ.prod (stdGaussian V)) A := by
      rw [Measure.prod_apply_symm hA]
      trans ∫⁻ _ : V, μ {ω | fraction (R ω x) ∈ s} ∂stdGaussian V
      · simp
      apply lintegral_congr_ae
      filter_upwards [gaussian_ne_zero (l := l) hk] with y hy
      have he := congrArg (fun ν : Measure ℝ => ν s) (direction_law h hx hy)
      have hm (z : V) : Measurable (fun ω => fraction (R ω z)) :=
        measurable_fraction.comp (eval_measurable h z)
      rw [Measure.map_apply (hm x) hs, Measure.map_apply (hm y) hs] at he
      exact he
    _ = _ := by
      rw [Measure.prod_apply hA, Measure.map_apply measurable_fraction hs]
      have he (ω : Ω) : stdGaussian V (Prod.mk ω ⁻¹' A) = stdGaussian V (fraction ⁻¹' s) := by
        calc
          _ = (stdGaussian V).map (R ω) (fraction ⁻¹' s) :=
            (Measure.map_apply (R ω).continuous.measurable (measurable_fraction hs)).symm
          _ = _ := by rw [stdGaussian_map]
      simp_rw [he]
      simp

private lemma tails (h : IsUniform μ R) (hk : 0 < k) (hl : 0 < l)
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) {x : V} (hx : x ≠ 0) :
    μ.real {ω | ‖project (R ω) x‖ ^ 2 ≤ (1 - ε) * ‖x‖ ^ 2} ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 4) ∧
    μ.real {ω | (1 + ε) * ‖x‖ ^ 2 ≤ ‖project (R ω) x‖ ^ 2} ≤
      Real.exp (-((k : ℝ) / 2) * (ε ^ 2 / 2 - ε ^ 3 / 3)) := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < (k : ℝ) + l := by positivity
  have hscale (ω : Ω) : fraction (R ω x) =
      ‖project (R ω) x‖ ^ 2 / ‖x‖ ^ 2 * k / ((k : ℝ) + l) := by
    rw [norm_project_sq, fraction, (R ω).norm_map]
    field_simp
  have law (s : Set ℝ) (hs : MeasurableSet s) :
      μ {ω | fraction (R ω x) ∈ s} = (chiSquareMeasure k).prod (chiSquareMeasure l)
        {z | z.1 / (z.1 + z.2) ∈ s} := by
    rw [frame_fraction h hk hx hs, gaussian_fraction hk hl, Measure.map_apply (by fun_prop) hs]
    rfl
  constructor
  · have he : {ω | ‖project (R ω) x‖ ^ 2 ≤ (1 - ε) * ‖x‖ ^ 2} =
        {ω | fraction (R ω x) ∈ Set.Iic ((1 - ε) * k / ((k : ℝ) + l))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, hscale]
      field_simp
    rw [measureReal_def, he, law _ measurableSet_Iic]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (chiSquareRatio_measure_le_one_sub hk hl h₀ h₁)).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  · have he : {ω | (1 + ε) * ‖x‖ ^ 2 ≤ ‖project (R ω) x‖ ^ 2} =
        {ω | fraction (R ω x) ∈ Set.Ici ((1 + ε) * k / ((k : ℝ) + l))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, hscale]
      field_simp
    rw [measureReal_def, he, law _ measurableSet_Ici]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (chiSquareRatio_measure_ge_one_add hk hl h₀)).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_pos _).le)

-- Adding one point to an n-point set creates only n new unordered pairs.
omit [IsProbabilityMeasure μ] in
private lemma pair_bound {α : Type*} (B : α → α → Set Ω) (b : ℝ)
    (diag : ∀ x, B x x = ∅) (symm : ∀ x y, B x y = B y x)
    (bound : ∀ x y, x ≠ y → μ.real (B x y) ≤ 2 * b) (S : Finset α) :
    μ.real (⋃ x ∈ S, ⋃ y ∈ S, B x y) ≤ (S.card : ℝ) * (S.card - 1 : ℝ) * b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have he : (⋃ x ∈ insert a S, ⋃ y ∈ insert a S, B x y) =
        (⋃ x ∈ S, ⋃ y ∈ S, B x y) ∪ ⋃ y ∈ S, B a y := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨x, rfl | hx, y, rfl | hy, hxy⟩
        · simp [diag] at hxy
        · exact Or.inr ⟨y, hy, hxy⟩
        · rw [symm] at hxy
          exact Or.inr ⟨x, hx, hxy⟩
        · exact Or.inl ⟨x, hx, y, hy, hxy⟩
      · rintro (⟨x, hx, y, hy, hxy⟩ | ⟨y, hy, hay⟩)
        · exact ⟨x, Or.inr hx, y, Or.inr hy, hxy⟩
        · exact ⟨a, Or.inl rfl, y, Or.inr hy, hay⟩
    have hnew : μ.real (⋃ y ∈ S, B a y) ≤ (S.card : ℝ) * (2 * b) := by
      refine (measureReal_biUnion_finset_le S _).trans ?_
      rw [← nsmul_eq_mul]
      exact S.sum_le_card_nsmul _ _ fun y hy => bound a y (by rintro rfl; contradiction)
    rw [he, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    exact (measureReal_union_le _ _).trans ((add_le_add ih hnew).trans_eq (by ring))

private lemma dimension_bound {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (hd : 4 / a * Real.log N ≤ (k : ℝ)) :
    (N : ℝ) * (N - 1 : ℝ) * Real.exp (-((k : ℝ) / 2) * a) ≤ 1 - 1 / (N : ℝ) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N : ℝ) := by positivity
  have he : Real.exp (-((k : ℝ) / 2) * a) ≤ ((N : ℝ)⁻¹) ^ 2 := by
    rw [← Real.exp_log hn, ← Real.exp_neg, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hs := mul_le_mul_of_nonneg_right hd ha.le
    rw [show 4 / a * Real.log N * a = 4 * Real.log N by field_simp] at hs
    norm_num
    linarith
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hn.le (sub_nonneg.mpr h1))).trans_eq ?_
  field_simp

/-- **Distributional Johnson–Lindenstrauss lemma.** Write $d=k+l$ with $k,l>0$, and take
$0 < \varepsilon < 1$. Let $R$ be a random orthogonal transformation of $\mathbb R^d$ with
jointly measurable evaluation and right-invariant law. The map $f$ takes the first $k$
coordinates of $Rx$ and scales them by $\sqrt{d/k}$. This projects onto the uniformly random
plane obtained by pulling the first coordinate block back by $R$, in its pulled-back basis.

For each fixed nonzero $x$, the events $\|f(x)\|^2\le (1-\varepsilon)\|x\|^2$ and
$\|f(x)\|^2\ge (1+\varepsilon)\|x\|^2$ have probabilities at most
$\exp(-k\varepsilon^2/4)$ and $b=\exp(-ka/2)$ respectively, where
$a=\varepsilon^2/2-\varepsilon^3/3$. The probability of falling outside the closed interval
is at most $2b$. For a set of $N>0$ points, if $k\ge (4/a)\log N$, then with probability at
least $1/N$ all squared distances change by factors between $1-\varepsilon$ and
$1+\varepsilon$, inclusive.

Source: The ATLAS page *Distributional Johnson–Lindenstrauss lemma* credits S. Dasgupta and
A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*, Random Structures
& Algorithms 22(1), 60–65 (2003), Lemma 2.2(a,b) and Theorem 2.1 with its proof
(not read; unverified). The frame formulation and its reduction to the chi-square ratio
bounds are derived here. -/
theorem statement (h : IsUniform μ R) (hk : 0 < k) (hl : 0 < l)
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    let a := ε ^ 2 / 2 - ε ^ 3 / 3
    let b := Real.exp (-((k : ℝ) / 2) * a)
    let good := fun (ω : Ω) (x : V) =>
      (1 - ε) * ‖x‖ ^ 2 ≤ ‖project (R ω) x‖ ^ 2 ∧ ‖project (R ω) x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2
    (∀ x : V, x ≠ 0 →
      μ.real {ω | ‖project (R ω) x‖ ^ 2 ≤ (1 - ε) * ‖x‖ ^ 2} ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 4) ∧
      μ.real {ω | (1 + ε) * ‖x‖ ^ 2 ≤ ‖project (R ω) x‖ ^ 2} ≤ b ∧
      μ.real {ω | ¬good ω x} ≤ 2 * b) ∧
    ∀ X : Finset V, 0 < X.card → 4 / a * Real.log X.card ≤ (k : ℝ) →
      1 / (X.card : ℝ) ≤ μ.real {ω | ∀ x ∈ X, ∀ y ∈ X, good ω (x - y)} := by
  intro a b good
  have hb : Real.exp (-(k : ℝ) * ε ^ 2 / 4) ≤ b := by
    apply Real.exp_le_exp.mpr
    dsimp only [a]
    linarith [show 0 ≤ (k : ℝ) * ε ^ 3 by positivity]
  have hbad (x : V) (hx : x ≠ 0) : μ.real {ω | ¬good ω x} ≤ 2 * b := by
    obtain ⟨hlo, hhi⟩ := tails h hk hl h₀ h₁ hx
    have hsub : {ω | ¬good ω x} ⊆ {ω | ‖project (R ω) x‖ ^ 2 ≤ (1 - ε) * ‖x‖ ^ 2} ∪
        {ω | (1 + ε) * ‖x‖ ^ 2 ≤ ‖project (R ω) x‖ ^ 2} := by
      intro ω hω
      by_cases hlow : (1 - ε) * ‖x‖ ^ 2 ≤ ‖project (R ω) x‖ ^ 2
      · exact Or.inr (le_of_not_ge fun hu => hω ⟨hlow, hu⟩)
      · exact Or.inl (le_of_not_ge hlow)
    rw [two_mul]
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (hlo.trans hb) hhi))
  refine ⟨fun x hx => ⟨(tails h hk hl h₀ h₁ hx).1, (tails h hk hl h₀ h₁ hx).2, hbad x hx⟩, ?_⟩
  intro X hX hd
  let B := fun x y : V => {ω | ¬good ω (x - y)}
  have hdg (x : V) : B x x = ∅ := by simp [B, good]
  have hsy (x y : V) : B x y = B y x := by
    simp only [B, good, map_sub, norm_sub_rev x y, norm_sub_rev (project _ x) (project _ y)]
  have hp := pair_bound (μ := μ) B b hdg hsy (fun x y hxy => hbad _ (sub_ne_zero.mpr hxy)) X
  have ha : 0 < a := by
    dsimp only [a]
    nlinarith [mul_pos (sq_pos_of_pos h₀) (sub_pos.mpr h₁)]
  have hmeas : MeasurableSet (⋃ x ∈ X, ⋃ y ∈ X, B x y) := by
    refine X.measurableSet_biUnion fun x _ => X.measurableSet_biUnion fun y _ => ?_
    have hm : Measurable fun ω => ‖project (R ω) (x - y)‖ ^ 2 := by
      simp_rw [norm_project_sq]
      have := eval_measurable h (x - y)
      fun_prop
    exact ((measurableSet_le measurable_const hm).inter
      (measurableSet_le hm measurable_const)).compl
  have hc : {ω | ∀ x ∈ X, ∀ y ∈ X, good ω (x - y)} = (⋃ x ∈ X, ⋃ y ∈ X, B x y)ᶜ := by
    ext ω
    simp [B]
  rw [hc, probReal_compl_eq_one_sub hmeas]
  exact le_sub_comm.mp (hp.trans (dimension_bound ha hX hd))

end RandomProjection
