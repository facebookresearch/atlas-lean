/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathlibExt.Analysis.Complex.Bloch
import MathlibExt.Analysis.Complex.Hurwitz
import Mathlib.Order.Zorn
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import MathlibExt.Analysis.Complex.CauchyGreen
import MathlibExt.Analysis.SchauderCompactImage

/-!
# Extension of holomorphic motions

Every holomorphic motion of a planar set over the unit disc extends to the whole plane.
The proof constructs a trajectory avoiding finitely many moving points on each smaller disc.
Bloch’s theorem gives compactness after lifting the normalized trajectories, and Hurwitz’s
theorem preserves disjointness in the limit. Zorn’s lemma then extends the motion to all points.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-7082`), CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem7082Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-7082`), CC BY 4.0. -/

/-- **Open unit disc.** The open unit disc $\mathbb{D}$ is the set of complex numbers $z$ with
$|z| < 1$, the open ball of radius $1$ about $0$ in $\mathbb{C}$. -/
noncomputable def UnitDisc : Set ℂ := Metric.ball (0 : ℂ) 1

/-- **Injectivity at each parameter of the disc.** Let $\mathbb{D}$ be the open unit disc, $E$ a
set of complex numbers and $F$ a function assigning a complex number $F(w, z)$ to each pair of
complex numbers $w, z$. Condition (a) holds for $E$ and $F$ when, for every $z \in \mathbb{D}$,
the map $w \mapsto F(w, z)$ is injective on $E$.

This is condition (a) of Problem 7.82 in AMR-022-7082. -/
def IsInjectiveInParam (E : Set ℂ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∀ z ∈ UnitDisc, Set.InjOn (fun w => F w z) E

/-- **Holomorphic dependence of a motion on the parameter.** Let $\mathbb{D}$ be the open unit
disc, $E$ a set of complex numbers and $F$ a function assigning a complex number $F(w, z)$ to
each pair of complex numbers $w, z$. Condition (b) holds for $E$ and $F$ when, for every
$w \in E$, the map $z \mapsto F(w, z)$ is analytic on $\mathbb{D}$.

This is condition (b) of Problem 7.82 in AMR-022-7082. -/
def IsAnalyticInDisc (E : Set ℂ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∀ w ∈ E, AnalyticOn ℂ (F w) UnitDisc

/-- **Motion equal to the identity at parameter zero.** Let $E$ be a set of complex numbers and
$F$ a function assigning a complex number $F(w, z)$ to each pair of complex numbers $w, z$.
Condition (c) holds for $E$ and $F$ when $F(w, 0) = w$ for every $w \in E$.

This is condition (c) of Problem 7.82 in AMR-022-7082. -/
def IsNormalizedAtZero (E : Set ℂ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∀ w ∈ E, F w 0 = w

/-- **Agreement of two motions on a set.** Let $\mathbb{D}$ be the open unit disc, $E$ a set of
complex numbers, and $F$ and $G$ functions assigning complex numbers $F(w, z)$ and $G(w, z)$ to
each pair of complex numbers $w, z$. Then $G$ agrees with $F$ on $E$ when $G(w, z) = F(w, z)$
for every $w \in E$ and every $z \in \mathbb{D}$. -/
def AgreesOnDisc (E : Set ℂ) (F G : ℂ → ℂ → ℂ) : Prop :=
  ∀ w ∈ E, ∀ z ∈ UnitDisc, G w z = F w z

/-- **Extension problem for holomorphic motions.** Let $\mathbb{D}$ be the open unit disc. The
proposition asserts the following. Let $E$ be a set of complex numbers and $F$ a function
assigning a complex number $F(w, z)$ to each pair of complex numbers $w, z$, such that (a) for
every $z \in \mathbb{D}$ the map $w \mapsto F(w, z)$ is injective on $E$, (b) for every
$w \in E$ the map $z \mapsto F(w, z)$ is analytic on $\mathbb{D}$, and (c) $F(w, 0) = w$ for
every $w \in E$. Then there is a function $G$ of the same kind that satisfies (a), (b) and (c)
with $E$ replaced by $\mathbb{C}$ and has $G(w, z) = F(w, z)$ for all $w \in E$ and all
$z \in \mathbb{D}$.

Conditions (a), (b) and (c) say that $F$ is a holomorphic motion of $E$ over $\mathbb{D}$; the
question, due to Sullivan, Thurston and Royden, is whether every such motion extends to a
holomorphic motion of the whole plane.

Source: AMR-022-7082, Problem 7.82. -/
def conjecture : Prop :=
  ∀ (E : Set ℂ) (F : ℂ → ℂ → ℂ),
    IsInjectiveInParam E F →
      IsAnalyticInDisc E F →
        IsNormalizedAtZero E F →
          ∃ G : ℂ → ℂ → ℂ,
            IsInjectiveInParam Set.univ G ∧
              IsAnalyticInDisc Set.univ G ∧
                IsNormalizedAtZero Set.univ G ∧ AgreesOnDisc E F G

open MeasureTheory Set

private theorem cauchyGreen_bound (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ) (M : ℝ),
      (∀ w ∉ Metric.closedBall 0 R, g w = 0) → (∀ w, ‖g w‖ ≤ M) →
      ∀ z, ‖Complex.cauchyGreenTransform g z‖ ≤ C * M := by
  let K := Metric.closedBall (0 : ℂ) (2 * R + 1)
  let A := ∫ t in K, ‖Complex.cauchyGreenKernel t‖
  let B := Real.pi⁻¹ * (volume (Metric.closedBall (0 : ℂ) R)).toReal
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  refine ⟨max A B, hA.trans (le_max_left ..), fun g M hg hgM z => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgM 0)
  by_cases hz : ‖z‖ ≤ R + 1
  · calc
      ‖Complex.cauchyGreenTransform g z‖ =
          ‖∫ t in K, Complex.cauchyGreenKernel t * g (z - t)‖ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · rfl
        · intro t ht
          have hxt : z - t ∉ Metric.closedBall 0 R := by
            intro h
            apply ht
            rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
            calc
              ‖t‖ = ‖z - (z - t)‖ := by rw [sub_sub_cancel]
              _ ≤ ‖z‖ + ‖z - t‖ := norm_sub_le _ _
              _ ≤ 2 * R + 1 := by linarith
          rw [hg _ hxt, mul_zero]
      _ ≤ ∫ t in K, ‖Complex.cauchyGreenKernel t‖ * M := by
        apply norm_integral_le_of_norm_le
        · exact ((Complex.locallyIntegrable_cauchyGreenKernel.integrableOn_isCompact
              (isCompact_closedBall _ _)).norm).mul_const M
        · exact ae_of_all _ fun t => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hgM _) (norm_nonneg _)
      _ = A * M := integral_mul_const M _
      _ ≤ max A B * M := mul_le_mul_of_nonneg_right (le_max_left ..) hM
  · have hπ : ‖(Real.pi : ℂ)⁻¹‖ = Real.pi⁻¹ := by
      simp [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hset : (∫ w in Metric.closedBall 0 R, g w / (z - w)) =
        ∫ w, g w / (z - w) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hg w hw, zero_div]
    rw [Complex.cauchyGreenTransform_apply', norm_mul, hπ, ← hset]
    calc
      _ ≤ Real.pi⁻¹ * ((volume (Metric.closedBall (0 : ℂ) R)).toReal * M) := by
        gcongr
        rw [mul_comm ((volume (Metric.closedBall (0 : ℂ) R)).toReal) M]
        apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
        intro w hw
        have hw' : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hzw : 1 ≤ ‖z - w‖ := by
          linarith [norm_sub_norm_le z w]
        rw [norm_div]
        exact (div_le_self (norm_nonneg _) hzw).trans (hgM _)
      _ = B * M := (mul_assoc ..).symm
      _ ≤ max A B * M := mul_le_mul_of_nonneg_right (le_max_right ..) hM

private theorem uniformEquicontinuous_cauchyGreen {ι : Type*} {R M : ℝ}
    (g : ι → ℂ → ℂ) (hg : ∀ i, AEStronglyMeasurable (g i))
    (hs : ∀ i w, w ∉ Metric.closedBall 0 R → g i w = 0)
    (hM : ∀ i w, ‖g i w‖ ≤ M) :
    UniformEquicontinuous
      (fun i (z : Metric.closedBall (0 : ℂ) R) => Complex.cauchyGreenTransform (g i) z) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Metric.uniformEquicontinuous_iff]
    exact fun ε hε => ⟨1, one_pos, fun _ _ _ i => isEmptyElim i⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM i₀ 0)
  let K := Metric.closedBall (0 : ℂ) R
  let L := Metric.closedBall (0 : ℂ) (R + R)
  let q := L.indicator Complex.cauchyGreenKernel
  have hq : Integrable q := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    (Complex.locallyIntegrable_cauchyGreenKernel.integrableOn_isCompact (isCompact_closedBall _ _))
  have hrepr (i) (z : K) :
      Complex.cauchyGreenTransform (g i) z = ∫ w in K, q (z - w) * g i w := by
    calc
      _ = ∫ w, Complex.cauchyGreenKernel (z - w) * g i w := by
        rw [Complex.cauchyGreenTransform_apply,
          ← integral_sub_left_eq_self (fun w => Complex.cauchyGreenKernel (z - w) * g i w)
            volume z]
        simp only [sub_sub_cancel, Complex.cauchyGreenKernel]
      _ = ∫ w in K, Complex.cauchyGreenKernel (z - w) * g i w := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
          rw [hs i w hw, mul_zero]
      _ = _ := by
        refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun w hw => ?_
        have hzw : (z : ℂ) - w ∈ L := by
          simp only [L, Metric.mem_closedBall, dist_zero_right]
          exact (norm_sub_le _ _).trans (add_le_add
            (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using z.property)
            (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hw))
        dsimp only [q]; rw [indicator_of_mem hzw]
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  let η := ε / (4 * (M + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨k, hkS, hkq, hk, hki⟩ := hq.exists_hasCompactSupport_integral_sub_le hη
  let m := (volume K).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (hk.uniformContinuous_of_tendsto_cocompact hkS.is_zero_at_infty)
    (η / (m + 1)) (by positivity)
  have hErr (i) (z : K) :
      dist (Complex.cauchyGreenTransform (g i) z) (∫ w in K, k (z - w) * g i w) ≤ η * M := by
    have hi (u : ℂ → ℂ) (hu : Integrable u) :
        IntegrableOn (fun w => u (z - w) * g i w) K :=
      ((hu.comp_sub_left z).mul_bdd (hg i)
        (ae_of_all _ (hM i))).integrableOn
    have hmajor : Integrable (fun w => ‖(q - k) (z - w)‖ * M) :=
      (((hq.sub hki).norm).comp_sub_left z).mul_const M
    rw [dist_eq_norm, hrepr, ← integral_sub (hi q hq) (hi k hki)]
    calc
      _ ≤ ∫ w in K, ‖(q - k) (z - w)‖ * M := by
        refine norm_integral_le_of_norm_le hmajor.integrableOn (ae_of_all _ fun w => ?_)
        rw [← sub_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hM i w) (norm_nonneg _)
      _ ≤ ∫ w, ‖(q - k) (z - w)‖ * M :=
        setIntegral_le_integral hmajor (ae_of_all _ fun w => mul_nonneg (norm_nonneg _) hM₀)
      _ = (∫ w, ‖q w - k w‖) * M := by
        rw [integral_mul_const]
        congr 1
        exact integral_sub_left_eq_self (fun w => ‖q w - k w‖) volume z
      _ ≤ η * M := mul_le_mul_of_nonneg_right hkq hM₀
  refine ⟨δ, hδ, fun z z' hzz i => ?_⟩
  let A (x : K) := ∫ w in K, k (x - w) * g i w
  have hDist : dist (A z) (A z') ≤ m * (η / (m + 1) * M) := by
    have hi (x : K) : IntegrableOn (fun w => k (x - w) * g i w) K :=
      ((hki.comp_sub_left (x : ℂ)).mul_bdd (hg i)
        (ae_of_all _ (hM i))).integrableOn
    dsimp only [A]
    rw [dist_eq_norm, ← integral_sub (hi z) (hi z')]
    rw [mul_comm m]
    apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    intro w _
    rw [← sub_mul, norm_mul, ← dist_eq_norm]
    have hd : dist ((z : ℂ) - w) ((z' : ℂ) - w) < δ := by
      rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact hzz
    exact mul_le_mul (hclose hd).le (hM i w) (norm_nonneg _) (by positivity)
  have hratio : m * (η / (m + 1) * M) ≤ η * M := by
    have hfrac : m / (m + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc
      _ = (m / (m + 1)) * (η * M) := by ring
      _ ≤ η * M := by simpa using mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ η * M)
  calc
    _ ≤ dist (Complex.cauchyGreenTransform (g i) z) (A z) +
        (dist (A z) (A z') + dist (A z') (Complex.cauchyGreenTransform (g i) z')) :=
      (dist_triangle _ (A z) _).trans (add_le_add_right (dist_triangle _ (A z') _) _)
    _ ≤ η * M + (η * M + η * M) :=
      add_le_add (hErr i z) (add_le_add (hDist.trans hratio) (by simpa [dist_comm] using hErr i z'))
    _ < ε := by
      dsimp [η]
      have h : ε * M / (4 * (M + 1)) ≤ ε / 4 := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
      rw [div_mul_eq_mul_div]
      linarith

private theorem hasCompactSupport_of_eq_zero_off_ball {g : ℂ → ℂ} {R : ℝ}
    (hg : ∀ w ∉ Metric.closedBall 0 R, g w = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall _ _) hg

private theorem cauchyGreen_sub {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (z : ℂ) :
    Complex.cauchyGreenTransform (f - g) z =
      Complex.cauchyGreenTransform f z - Complex.cauchyGreenTransform g z := by
  have hi {u : ℂ → ℂ} (hu : HasCompactSupport u) (huc : Continuous u) :
      Integrable (fun t => (Real.pi : ℂ)⁻¹ * t⁻¹ * u (z - t)) :=
    hu.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ)
      Complex.locallyIntegrable_cauchyGreenKernel huc z
  rw [Complex.cauchyGreenTransform_apply, Complex.cauchyGreenTransform_apply,
    Complex.cauchyGreenTransform_apply, ← integral_sub (hi hfs hf) (hi hgs hg)]
  simp only [Pi.sub_apply, mul_sub]

-- Schauder gives a fixed point of the Cauchy–Green transform followed by the cutoff field.
private theorem exists_fixed_source {r R M : ℝ} (hr : r ≤ R)
    (Φ : ℂ → ℂ → ℂ) (hΦ : UniformContinuous (Function.uncurry Φ))
    (hΦS : ∀ z ∉ Metric.closedBall 0 r, ∀ w, Φ z w = 0) (hΦM : ∀ z w, ‖Φ z w‖ ≤ M)
    (a : ℂ) :
    ∃ g : ℂ → ℂ, Continuous g ∧ (∀ z ∉ Metric.closedBall 0 R, g z = 0) ∧
      ∀ z, g z = Φ z (a + Complex.cauchyGreenTransform g z - Complex.cauchyGreenTransform g 0) := by
  classical
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hΦM 0 0)
  let K := Metric.closedBall (0 : ℂ) R
  let K' := (Metric.ball (0 : ℂ) R)ᶜ
  have hΦK' : ∀ z ∈ K', ∀ w, Φ z w = 0 := by
    intro z hz w
    have hcl : IsClosed {z : ℂ | Φ z w = 0} :=
      isClosed_eq (hΦ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    refine closure_minimal (s := (Metric.closedBall (0 : ℂ) r)ᶜ) (fun y hy => hΦS y hy w) hcl ?_
    rw [closure_compl]
    intro hint
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [Metric.closedBall_zero, interior_singleton] at hint
      exact hint
    · rw [interior_closedBall _ hr0] at hint
      exact hz (Metric.ball_subset_ball hr hint)
  let g (v : BoundedContinuousFunction K ℂ) (z : ℂ) : ℂ := if hz : z ∈ K then Φ z (v ⟨z, hz⟩) else 0
  have g_in (v : BoundedContinuousFunction K ℂ) (z : K) : g v z = Φ z (v z) :=
    dite_eq_left z.property
  have g_out (v : BoundedContinuousFunction K ℂ) (z : ℂ) (hz : z ∉ K) : g v z = 0 :=
    dite_eq_right hz
  have g_zero (v : BoundedContinuousFunction K ℂ) (z : ℂ)
      (hz : z ∉ Metric.closedBall 0 r) : g v z = 0 := by
    by_cases hzK : z ∈ K
    · exact (g_in v ⟨z, hzK⟩).trans (hΦS z hz _)
    · exact g_out _ _ hzK
  have g_cont (v : BoundedContinuousFunction K ℂ) : Continuous (g v) := by
    have h₁ : ContinuousOn (g v) K := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun z : K => Φ z (v z)) :=
        hΦ.continuous.comp (continuous_subtype_val.prodMk v.continuous)
      exact hc.congr (fun z => (g_in v z).symm)
    have h₂ : ContinuousOn (g v) K' := by
      refine (continuousOn_const (c := (0 : ℂ))).congr fun z hz => ?_
      by_cases hzK : z ∈ K
      · exact (g_in v ⟨z, hzK⟩).trans (hΦK' z hz _)
      · exact g_out v z hzK
    have hU : K ∪ K' = univ := eq_univ_of_forall fun z => by
      by_cases hz : z ∈ Metric.ball (0 : ℂ) R
      · exact Or.inl (Metric.ball_subset_closedBall hz)
      · exact Or.inr hz
    rw [← continuousOn_univ, ← hU]
    exact h₁.union_of_isClosed h₂ Metric.isClosed_closedBall Metric.isOpen_ball.isClosed_compl
  have g_sup (v : BoundedContinuousFunction K ℂ) : HasCompactSupport (g v) :=
    hasCompactSupport_of_eq_zero_off_ball (g_out v)
  have g_bound (v : BoundedContinuousFunction K ℂ) (z : ℂ) : ‖g v z‖ ≤ M := by
    by_cases hz : z ∈ K
    · exact (g_in v ⟨z, hz⟩ ▸ hΦM z (v ⟨z, hz⟩))
    · simpa [g_out v z hz] using hM₀
  obtain ⟨C, hC, hCb⟩ := cauchyGreen_bound R
  have T_cont (v : BoundedContinuousFunction K ℂ) :
      Continuous (Complex.cauchyGreenTransform (g v)) :=
    (g_sup v).continuous_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      Complex.locallyIntegrable_cauchyGreenKernel (g_cont v)
  let T (v : BoundedContinuousFunction K ℂ) := Complex.cauchyGreenTransform (g v)
  have instLocalAuto1 : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F (v : BoundedContinuousFunction K ℂ) : BoundedContinuousFunction K ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z : K => a + T v z - T v 0, by
      have h : Continuous (fun z : K => T v z) := (T_cont v).comp continuous_subtype_val
      exact (h.const_add a).sub (continuous_const (y := T v 0))⟩
  have F_eq (v : BoundedContinuousFunction K ℂ) (z : K) : F v z = a + T v z - T v 0 := rfl
  have hF : Continuous F := by
    rw [Metric.continuous_iff]
    intro v ε hε
    let η := ε / (3 * (C + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hΦ η hη
    refine ⟨δ, hδ, fun {u} huv => ?_⟩
    have hgu (z : ℂ) : ‖(g u - g v) z‖ ≤ η := by
      by_cases hz : z ∈ K
      · rw [Pi.sub_apply, g_in u ⟨z, hz⟩, g_in v ⟨z, hz⟩, ← dist_eq_norm]
        apply (hclose (a := (z, u ⟨z, hz⟩)) (b := (z, v ⟨z, hz⟩)) ?_).le
        simpa [Prod.dist_eq, dist_self, max_lt_iff, hδ] using
          (BoundedContinuousFunction.dist_coe_le_dist (x := ⟨z, hz⟩)).trans_lt huv
      · simp [g_out u z hz, g_out v z hz, hη.le]
    have hTu (z : ℂ) : ‖T u z - T v z‖ ≤ C * η := by
      rw [← cauchyGreen_sub (g_cont u) (g_cont v) (g_sup u) (g_sup v)]
      exact hCb _ _ (fun z hz => by simp [g_out u z hz, g_out v z hz]) hgu z
    have hdist : dist (F u) (F v) ≤ 2 * (C * η) := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun z => ?_
      rw [F_eq, F_eq, dist_eq_norm]
      have heq : a + T u z - T u 0 - (a + T v z - T v 0) =
          (T u z - T v z) - (T u 0 - T v 0) := by ring
      rw [heq, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hTu z) (hTu 0))
    refine hdist.trans_lt ?_
    have h : C * η ≤ ε / 3 := by
      dsimp [η]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    linarith
  have hFC : IsCompact (closure (F '' (univ : Set (BoundedContinuousFunction K ℂ)))) := by
    apply BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : ℂ) (‖a‖ + C * M + C * M)) (isCompact_closedBall _ _)
    · rintro _ z ⟨v, -, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, F_eq]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl (hCb _ _ (g_out v) (g_bound v) z)))
        (hCb _ _ (g_out v) (g_bound v) 0))
    · have h := Metric.uniformEquicontinuous_iff.mp
        (uniformEquicontinuous_cauchyGreen g (fun v => (g_cont v).aestronglyMeasurable)
          g_out g_bound)
      apply UniformEquicontinuous.equicontinuous
      rw [Metric.uniformEquicontinuous_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := h ε hε
      refine ⟨δ, hδ, fun z z' hzz W => ?_⟩
      obtain ⟨v, -, hv⟩ := W.property
      rw [← hv, F_eq, F_eq, dist_eq_norm]
      convert hbound z z' hzz v using 1
      rw [dist_eq_norm]
      congr 1
      ring
  obtain ⟨v, -, hv⟩ := MathlibExt.Analysis.SchauderCompactImage.exists_fixedPoint (𝕜 := ℂ)
    univ_nonempty isClosed_univ convex_univ (mapsTo_univ _ _) hF.continuousOn hFC
  refine ⟨g v, g_cont v, g_out v, fun z => ?_⟩
  by_cases hz : z ∈ K
  · rw [g_in v ⟨z, hz⟩, ← F_eq v ⟨z, hz⟩, hv]
  · rw [g_out v z hz, hΦS z (fun h => hz (Metric.closedBall_subset_closedBall hr h))]

open Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Complex.HartogsWanted (barDeriv
  barDeriv_eq_zero_of_differentiableAt differentiableAt_of_barDeriv_eq_zero)

private theorem cauchyGreen_tendstoUniformly {ι : Type*} {l : Filter ι} {R : ℝ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ i, Continuous (F i))
    (hFS : ∀ i w, w ∉ Metric.closedBall 0 R → F i w = 0)
    (h : TendstoUniformly F f l) :
    TendstoUniformly (fun i => Complex.cauchyGreenTransform (F i))
      (Complex.cauchyGreenTransform f) l := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ => Filter.eventually_bot
  have hf : Continuous f := h.continuous (Frequently.of_forall hF)
  have hfS : ∀ w ∉ Metric.closedBall 0 R, f w = 0 := fun w hw =>
    tendsto_nhds_unique (h.tendsto_at w) (tendsto_const_nhds.congr fun i => (hFS i w hw).symm)
  obtain ⟨C, hC, hCb⟩ := cauchyGreen_bound R
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  let δ := ε / (C + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [h δ hδ] with i hi z
  rw [dist_eq_norm, ← cauchyGreen_sub hf (hF i) (hasCompactSupport_of_eq_zero_off_ball hfS)
    (hasCompactSupport_of_eq_zero_off_ball (hFS i))]
  refine (hCb (f - F i) δ (fun w hw => by simp [hfS w hw, hFS i w hw])
    (fun w => (by simpa [dist_eq_norm] using hi w : ‖(f - F i) w‖ < δ).le) z).trans_lt ?_
  dsimp [δ]
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

private theorem exists_smooth_approximation {R : ℝ} {f : ℂ → ℂ}
    (hf : Continuous f) (hfs : ∀ z ∉ Metric.closedBall 0 R, f z = 0) :
    ∃ F : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ ∞ (F n)) ∧
      (∀ n z, z ∉ Metric.closedBall 0 (R + 1) → F n z = 0) ∧
      TendstoUniformly F f atTop := by
  rcases le_or_gt R 0 with hR | hR
  · have hf0 : f = fun _ => 0 := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hf continuous_const fun z hz => ?_
      refine hfs z fun hz' => hz ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hz'
      exact norm_le_zero_iff.mp (hz'.trans hR)
    refine ⟨fun _ _ => 0, fun _ => contDiff_const, fun _ _ _ => rfl, ?_⟩
    rw [hf0]
    exact Metric.tendstoUniformly_iff.mpr fun ε hε => Eventually.of_forall fun _ _ => by simpa
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, by linarith⟩
  have hχ (z : ℂ) : χ z • f z = f z := by
    by_cases hz : z ∈ Metric.closedBall 0 R
    · simp [χ.one_of_mem_closedBall hz]
    · simp [hfs z hz]
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have H := fun n => (hf.uniformContinuous_of_tendsto_cocompact
    (hasCompactSupport_of_eq_zero_off_ball hfs).is_zero_at_infty).exists_contDiff_dist_le
    (by dsimp [ε]; positivity : 0 < ε n)
  choose G hG hd using H
  let F (n : ℕ) (z : ℂ) := χ z • G n z
  refine ⟨F, fun n => χ.contDiff.smul (hG n), ?_, ?_⟩
  · intro n z hz
    have hz' : χ.rOut ≤ dist z 0 := le_of_not_ge (fun h => hz (Metric.mem_closedBall.mpr h))
    simp [F, χ.zero_of_le_dist hz']
  · rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    have hlim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hlim.eventually_lt_const hδ] with n hn z
    calc
      dist (f z) (F n z) = χ z * dist (G n z) (f z) := by
        change dist (f z) (χ z • G n z) = _
        nth_rw 1 [← hχ z]
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg,
          ← dist_eq_norm, dist_comm (f z)]
      _ ≤ dist (G n z) (f z) := by
        simpa using mul_le_mul_of_nonneg_right χ.le_one (dist_nonneg (x := G n z) (y := f z))
      _ < δ := (hd n z).trans hn

private theorem barDeriv_const_add_transform {g : ℂ → ℂ} {c : ℂ}
    (hS : HasCompactSupport g) (h : ContDiff ℝ ∞ g) (z : ℂ) :
    barDeriv (fun w => c + Complex.cauchyGreenTransform g w) z = g z := by
  simpa only [barDeriv, fderiv_const_add] using
    Complex.barDeriv_cauchyGreenTransform hS (h.of_le (by simp)) z

private theorem barDeriv_subtract {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    barDeriv (f - g) z = barDeriv f z - barDeriv g z := by
  simp only [barDeriv, fderiv_sub hf hg, sub_apply]
  ring

private theorem barDeriv_integrating_factor {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    barDeriv (fun w => Complex.exp (-u w) * v w) z =
      Complex.exp (-u z) * (barDeriv v z - barDeriv u z * v z) := by
  let e : ℂ → ℂ := fun w => Complex.exp (-u w)
  have he : DifferentiableAt ℝ e z := hu.neg.cexp
  have hExp : fderiv ℝ e z = e z • -fderiv ℝ u z :=
    hu.hasFDerivAt.neg.cexp.fderiv
  change barDeriv (e * v) z = e z * (barDeriv v z - barDeriv u z * v z)
  simp only [barDeriv, fderiv_mul he hv, hExp, add_apply, smul_apply, smul_eq_mul, neg_apply]
  ring

private theorem uniform_limit_pair {ι : Type*} {l : Filter ι}
    {F G : ι → ℂ → ℂ} {f g : ℂ → ℂ}
    (hF : TendstoUniformly F f l) (hG : TendstoUniformly G g l) :
    TendstoUniformly (fun i z => (F i z, G i z)) (fun z => (f z, g z)) l := by
  rw [Metric.tendstoUniformly_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF ε hε, hG ε hε] with i hiF hiG z
  exact max_lt (hiF z) (hiG z)

private theorem uniform_limit_comp_of_bounded
    {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X] [UniformSpace Y]
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → X} {f : ℂ → X}
    (h : TendstoUniformly F f l) {k : X → Y} (hk : Continuous k)
    {x : X} {B : ℝ} (hb : ∀ z, dist (f z) x ≤ B) :
    TendstoUniformly (fun i z => k (F i z)) (fun z => k (f z)) l := by
  refine UniformContinuousOn.comp_tendstoUniformly_eventually
    (s := Metric.closedBall x (B + 1)) ?_ ?_
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hk.continuousOn) h
  · filter_upwards [Metric.tendstoUniformly_iff.mp h 1 zero_lt_one] with i hi z
    exact Metric.mem_closedBall.mpr ((dist_triangle (F i z) (f z) x).trans
      (by linarith [hb z, (hi z).le, dist_comm (F i z) (f z)]))
  · exact fun z => Metric.mem_closedBall.mpr ((hb z).trans (by linarith))

private theorem cauchyGreen_bounded_of_support {g : ℂ → ℂ} {R : ℝ}
    (hg : Continuous g) (hs : ∀ z ∉ Metric.closedBall 0 R, g z = 0) :
    ∃ B : ℝ, ∀ z, ‖Complex.cauchyGreenTransform g z‖ ≤ B := by
  obtain ⟨C, -, hC⟩ := cauchyGreen_bound R
  obtain ⟨M, hM⟩ := hg.norm.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_of_eq_zero_off_ball hs).norm
  have hm (z) := hM (mem_range_self z)
  exact ⟨C * M, hC g M hs hm⟩

-- Smooth approximation justifies the integrating factor for continuous sources.
private theorem integrating_factor_for_transform {R : ℝ}
    {p q d : ℂ → ℂ} {c : ℂ} (hp : Continuous p) (hq : Continuous q)
    (hpS : ∀ z ∉ Metric.closedBall 0 R, p z = 0)
    (hqS : ∀ z ∉ Metric.closedBall 0 R, q z = 0)
    (hd : ∀ z, d z = c + Complex.cauchyGreenTransform p z)
    (heq : ∀ z, p z = q z * d z)
    (z w : ℂ) :
    Complex.exp (-Complex.cauchyGreenTransform q z) * d z =
      Complex.exp (-Complex.cauchyGreenTransform q w) * d w := by
  obtain ⟨P, hP, hPS, hPlim⟩ := exists_smooth_approximation hp hpS
  obtain ⟨Q, hQ, hQS, hQlim⟩ := exists_smooth_approximation hq hqS
  have hps : ∀ z ∉ Metric.closedBall 0 (R + 1), p z = 0 :=
    fun z hz => hpS z (fun h => hz (Metric.closedBall_subset_closedBall (by linarith) h))
  have hqs : ∀ z ∉ Metric.closedBall 0 (R + 1), q z = 0 :=
    fun z hz => hqS z (fun h => hz (Metric.closedBall_subset_closedBall (by linarith) h))
  let U := fun n => Complex.cauchyGreenTransform (Q n)
  let V := fun n z => c + Complex.cauchyGreenTransform (P n) z
  let u := Complex.cauchyGreenTransform q
  have hU : TendstoUniformly U u atTop :=
    cauchyGreen_tendstoUniformly (fun n => (hQ n).continuous) hQS hQlim
  have hV : TendstoUniformly V d atTop := by
    have hc : TendstoUniformly (fun (_ : ℕ) (_ : ℂ) => c) (fun _ => c) atTop :=
      Metric.tendstoUniformly_iff.mpr fun ε hε => Eventually.of_forall fun _ _ => by simpa
    have h := hc.add
      (cauchyGreen_tendstoUniformly (fun n => (hP n).continuous) hPS hPlim)
    rw [funext hd]
    exact h
  obtain ⟨Bq, hBq⟩ := hq.norm.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_of_eq_zero_off_ball hqS).norm
  obtain ⟨Bp, hBp⟩ := cauchyGreen_bounded_of_support hp hpS
  obtain ⟨Bu, hBu⟩ := cauchyGreen_bounded_of_support hq hqS
  have hdB (z) : ‖d z‖ ≤ ‖c‖ + Bp := by
    rw [hd]
    exact (norm_add_le _ _).trans (add_le_add_right (hBp z) ‖c‖)
  have hProd :
      TendstoUniformly (fun n z => Q n z * V n z) (fun z => q z * d z) atTop := by
    refine uniform_limit_comp_of_bounded (uniform_limit_pair hQlim hV)
      (k := fun p : ℂ × ℂ => p.1 * p.2)
      (by fun_prop) (x := (0, 0)) (B := max Bq (‖c‖ + Bp)) (fun z => ?_)
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_le_max (hBq (mem_range_self z)) (hdB z)
  let E (n : ℕ) (z : ℂ) := Complex.exp (-U n z)
  let e (z : ℂ) := Complex.exp (-u z)
  have hE : TendstoUniformly E e atTop :=
    uniform_limit_comp_of_bounded hU (k := fun x => Complex.exp (-x)) (by fun_prop)
      (x := 0) (fun z => by simpa only [dist_zero_right, u] using hBu z)
  let b (n : ℕ) (z : ℂ) := E n z * (P n z - Q n z * V n z)
  have hb : TendstoUniformly b (fun _ => 0) atTop := by
    have hD : TendstoUniformly (fun n z => P n z - Q n z * V n z) (fun _ => 0) atTop := by
      simpa only [Pi.sub_def, heq, sub_self] using hPlim.sub hProd
    have H := uniform_limit_comp_of_bounded (uniform_limit_pair hE hD)
      (k := fun p : ℂ × ℂ => p.1 * p.2) (by fun_prop) (x := (0, 0))
      (B := Real.exp Bu) (fun z => by
        simp only [Prod.dist_eq, dist_zero_right, norm_zero, max_eq_left (norm_nonneg _)]
        exact (Complex.norm_exp_le_exp_norm _).trans
          (Real.exp_le_exp.mpr (by simpa only [norm_neg, u] using hBu z)))
    simpa only [mul_zero] using H
  have hUS (n) : ContDiff ℝ ∞ (U n) :=
    Complex.contDiff_cauchyGreenTransform (hasCompactSupport_of_eq_zero_off_ball (hQS n)) (hQ n)
  have hVS (n) : ContDiff ℝ ∞ (V n) :=
    contDiff_const.add (Complex.contDiff_cauchyGreenTransform
      (hasCompactSupport_of_eq_zero_off_ball (hPS n)) (hP n))
  have hbS (n z) (hz : z ∉ Metric.closedBall 0 (R + 1)) : b n z = 0 := by
    simp [b, hPS n z hz, hQS n z hz]
  have hbDiff (n) : ContDiff ℝ ∞ (b n) :=
    (hUS n).neg.cexp.mul ((hP n).sub ((hQ n).mul (hVS n)))
  have hbTrans := cauchyGreen_tendstoUniformly (fun n => (hbDiff n).continuous) hbS hb
  have hb0 (x : ℂ) : Complex.cauchyGreenTransform (fun _ => 0) x = 0 := by
    simp [Complex.cauchyGreenTransform_apply]
  let L (n : ℕ) (x : ℂ) := E n x * V n x - Complex.cauchyGreenTransform (b n) x
  have hLconst (n) : L n z = L n w := by
    have hTb : ContDiff ℝ ∞ (Complex.cauchyGreenTransform (b n)) :=
      Complex.contDiff_cauchyGreenTransform
        (hasCompactSupport_of_eq_zero_off_ball (hbS n)) (hbDiff n)
    have hC : ContDiff ℝ ∞ (fun x => E n x * V n x) := (hUS n).neg.cexp.mul (hVS n)
    have hL : Differentiable ℂ (L n) := by
      intro x
      apply differentiableAt_of_barDeriv_eq_zero ((hC.sub hTb).differentiable (by simp) x)
      change barDeriv ((fun x => E n x * V n x) - Complex.cauchyGreenTransform (b n)) x = 0
      rw [barDeriv_subtract (hC.differentiable (by simp) x) (hTb.differentiable (by simp) x),
        barDeriv_integrating_factor ((hUS n).differentiable (by simp) x)
          ((hVS n).differentiable (by simp) x)]
      rw [barDeriv_const_add_transform (hasCompactSupport_of_eq_zero_off_ball (hPS n)) (hP n),
        Complex.barDeriv_cauchyGreenTransform (hasCompactSupport_of_eq_zero_off_ball (hQS n))
          ((hQ n).of_le (by simp)),
        Complex.barDeriv_cauchyGreenTransform (hasCompactSupport_of_eq_zero_off_ball (hbS n))
          ((hbDiff n).of_le (by simp))]
      exact sub_self _
    obtain ⟨A, hA⟩ := cauchyGreen_bounded_of_support (hQ n).continuous (hQS n)
    obtain ⟨B, hB⟩ := cauchyGreen_bounded_of_support (hP n).continuous (hPS n)
    obtain ⟨C, hC'⟩ := cauchyGreen_bounded_of_support (hbDiff n).continuous (hbS n)
    refine hL.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
      ⟨Real.exp A * (‖c‖ + B) + C, ?_⟩) z w
    rintro _ ⟨x, rfl⟩
    have hE' : ‖E n x‖ ≤ Real.exp A :=
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa [U] using hA x))
    have hV' : ‖V n x‖ ≤ ‖c‖ + B :=
      (norm_add_le _ _).trans (add_le_add_right (hB x) ‖c‖)
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_mul _ _).trans_le (mul_le_mul hE' hV' (norm_nonneg _) (Real.exp_nonneg _))) (hC' x))
  have hlim (x : ℂ) : Tendsto (fun n => L n x) atTop (𝓝 (e x * d x)) := by
    have h := ((hE.tendsto_at x).mul (hV.tendsto_at x)).sub (hbTrans.tendsto_at x)
    simpa only [hb0, sub_zero] using h
  exact tendsto_nhds_unique (hlim z) ((hlim w).congr fun n => (hLconst n).symm)

private theorem holomorphic_transform_of_zero_on {R : ℝ} {g : ℂ → ℂ}
    (hg : Continuous g) (hgS : ∀ z ∉ Metric.closedBall 0 R, g z = 0)
    {U : Set ℂ} (hU : IsOpen U) (hgU : ∀ z ∈ U, g z = 0) :
    DifferentiableOn ℂ (Complex.cauchyGreenTransform g) U := by
  intro z hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  let χ : ContDiffBump z := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  obtain ⟨P, hP, hPS, hPlim⟩ := exists_smooth_approximation hg hgS
  let Q (n : ℕ) (w : ℂ) := (1 - χ w) • P n w
  have hχ (w : ℂ) : (1 - χ w) • g w = g w := by
    by_cases hw : w ∈ Metric.ball z δ
    · simp [hgU w (hball hw)]
    · simp [χ.zero_of_le_dist (le_of_not_gt (fun h => hw (Metric.mem_ball.mpr h)))]
  have hQ : ∀ n, ContDiff ℝ ∞ (Q n) :=
    fun n => (contDiff_const.sub χ.contDiff).smul (hP n)
  have hQS n w (hw : w ∉ Metric.closedBall (0 : ℂ) (R + 1)) : Q n w = 0 := by
    simp [Q, hPS n w hw]
  have hQlim : TendstoUniformly Q g atTop := by
    rw [Metric.tendstoUniformly_iff] at hPlim ⊢
    intro ε hε
    filter_upwards [hPlim ε hε] with n hn w
    have hfactor : 0 ≤ 1 - χ w := sub_nonneg.mpr χ.le_one
    calc
      dist (g w) (Q n w) = (1 - χ w) * dist (g w) (P n w) := by
        change dist (g w) ((1 - χ w) • P n w) = _
        nth_rw 1 [← hχ w]
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hfactor, ← dist_eq_norm]
      _ ≤ dist (g w) (P n w) :=
        mul_le_of_le_one_left dist_nonneg (sub_le_self _ χ.nonneg)
      _ < ε := hn w
  let V := Metric.ball z (δ / 2)
  have hA : TendstoUniformly (fun n => Complex.cauchyGreenTransform (Q n))
      (Complex.cauchyGreenTransform g) atTop :=
    cauchyGreen_tendstoUniformly (fun n => (hQ n).continuous) hQS hQlim
  have hHol (n) : DifferentiableOn ℂ (Complex.cauchyGreenTransform (Q n)) V := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_cauchyGreenTransform
      (hasCompactSupport_of_eq_zero_off_ball (hQS n)) ((hQ n).of_le (by simp))
    simp [Q, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
  have H := (hA.tendstoUniformlyOn (s := V)).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall hHol) Metric.isOpen_ball
  exact (H.differentiableAt (Metric.ball_mem_nhds z (half_pos hδ))).differentiableWithinAt

private theorem barDeriv_smooth {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (barDeriv f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hEval (v : ℂ) : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    hd.clm_apply contDiff_const
  unfold barDeriv
  exact contDiff_const.mul ((hEval 1).add (contDiff_const.mul (hEval Complex.I)))

private theorem barDeriv_zero_off_ball {f : ℂ → ℂ} {R : ℝ} {c : ℂ}
    (hf : ∀ z ∉ Metric.closedBall 0 R, f z = c) :
    ∀ z ∉ Metric.closedBall 0 R, barDeriv f z = 0 := by
  intro z hz
  have hloc : f =ᶠ[𝓝 z] (fun _ => c) :=
    Eventually.mono (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz) hf
  have hh : DifferentiableAt ℂ (fun _ : ℂ => c) z := differentiableAt_const _
  exact barDeriv_eq_zero_of_differentiableAt (hh.congr_of_eventuallyEq hloc)

private theorem transform_barDeriv_of_const_off_ball {f : ℂ → ℂ} {R : ℝ} {c : ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ z ∉ Metric.closedBall 0 R, f z = c) :
    ∀ z, f z = c + Complex.cauchyGreenTransform (barDeriv f) z := by
  let F : ℂ → ℂ := fun z => f z - c
  have hFS : HasCompactSupport F :=
    hasCompactSupport_of_eq_zero_off_ball (R := R) (fun w hw => by simp [F, hs w hw])
  have hF : ContDiff ℝ ∞ F := hf.sub contDiff_const
  have hEq : barDeriv F = barDeriv f := by
    funext z
    simp only [F, barDeriv, fderiv_sub_const]
  have hT := Complex.cauchyGreenTransform_barDeriv hFS (hF.of_le (by simp))
  rw [hEq] at hT
  intro z
  rw [hT]
  dsimp [F]
  ring

private theorem finite_separation {ι : Type*} [Finite ι] {R : ℝ}
    {f : ι → ℂ → ℂ} (hf : ∀ i, Continuous (f i))
    (hfs : ∀ i z, z ∉ Metric.closedBall 0 R → f i z = f i 0)
    (hinj : ∀ z, Function.Injective fun i => f i z) :
    ∃ δ > (0 : ℝ), ∀ i j, i ≠ j → ∀ z, δ ≤ dist (f i z) (f j z) := by
  let l := 𝓝[>] (0 : ℝ)
  have he (i j : ι) : ∀ᶠ δ in l, i ≠ j → ∀ z, δ ≤ dist (f i z) (f j z) := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (max R 0)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (le_max_right _ _)⟩ ((hf i).dist (hf j)).continuousOn
    have hpos : 0 < dist (f i x) (f j x) := dist_pos.mpr (fun h => hij (hinj x h))
    have hsmall : ∀ᶠ δ in l, δ < dist (f i x) (f j x) :=
      nhdsWithin_le_nhds (Iio_mem_nhds hpos)
    filter_upwards [hsmall] with δ hδ _ z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
    · exact hδ.le.trans (hx (Metric.closedBall_subset_closedBall (le_max_left _ _) hz))
    · rw [hfs i z hz, hfs j z hz]
      exact hδ.le.trans (hx (Metric.mem_closedBall_self (le_max_right _ _)))
  have hAll := eventually_all.mpr fun i => eventually_all.mpr fun j => he i j
  have hPos : ∀ᶠ δ in l, 0 < δ := self_mem_nhdsWithin
  exact (hPos.and hAll).exists

-- Match the field to each track’s antiholomorphic derivative in a disjoint tube around it.
private theorem exists_trajectory_smooth_tracks {ι : Type*} [Finite ι] {r R : ℝ}
    (f : ι → ℂ → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hfs : ∀ i z, z ∉ Metric.closedBall 0 R → f i z = f i 0)
    (hfh : ∀ i, DifferentiableOn ℂ (f i) (Metric.ball 0 r))
    (hinj : ∀ z, Function.Injective fun i => f i z)
    (a : ℂ) (ha : ∀ i, a ≠ f i 0) :
    ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (Metric.ball 0 r) ∧ v 0 = a ∧
      ∀ i z, v z ≠ f i z := by
  classical
  let instFintype : Fintype ι := Fintype.ofFinite ι
  obtain ⟨δ, hδ, hgap⟩ := finite_separation (fun i => (hf i).continuous) hfs hinj
  let χ : ContDiffBump (0 : ℂ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let b := fun i => barDeriv (f i)
  have hb (i) : Continuous (b i) := (barDeriv_smooth (hf i)).continuous
  have hbS (i) := barDeriv_zero_off_ball (hfs i)
  let Φ (z w : ℂ) : ℂ := ∑ i, χ (w - f i z) • b i z
  have hΦ (i z w) (hz : dist w (f i z) < δ / 4) : Φ z w = b i z := by
    have hχ : χ (w - f i z) = 1 :=
      χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hz.le))
    dsimp only [Φ]
    rw [Finset.sum_eq_single i]
    · simp [hχ]
    · intro j _ hji
      have hdist : δ / 2 ≤ dist (w - f j z) 0 := by
        have ht := dist_triangle (f j z) w (f i z)
        rw [dist_comm (f j z) w] at ht
        rw [dist_zero_right, ← dist_eq_norm]
        linarith [hgap j i hji z]
      simp [χ.zero_of_le_dist hdist]
    · simp
  have hΦS (z) (hz : z ∉ Metric.closedBall (0 : ℂ) R) (w) : Φ z w = 0 := by
    simp [Φ, b, fun i => hbS i z hz]
  have hΦcont : Continuous (Function.uncurry Φ) := by
    apply continuous_finsetSum
    intro i _
    exact (χ.continuous.comp (continuous_snd.sub ((hf i).continuous.comp
      continuous_fst))).smul ((hb i).comp continuous_fst)
  have hfBound (i : ι) : ∃ B ≥ (0 : ℝ), ∀ z, ‖f i z‖ ≤ B := by
    have hs : HasCompactSupport (fun z => f i z - f i 0) :=
      hasCompactSupport_of_eq_zero_off_ball (R := R) (fun z hz => by simp [hfs i z hz])
    obtain ⟨B, hB⟩ := ((hf i).continuous.sub continuous_const).norm
      |>.bddAbove_range_of_hasCompactSupport hs.norm
    have hB₀ := (norm_nonneg _).trans (hB (mem_range_self 0))
    refine ⟨B + ‖f i 0‖, add_nonneg hB₀ (norm_nonneg _), fun z => ?_⟩
    calc
      ‖f i z‖ = ‖f i z - f i 0 + f i 0‖ := by rw [sub_add_cancel]
      _ ≤ B + ‖f i 0‖ := (norm_add_le _ _).trans (add_le_add (hB (mem_range_self z)) le_rfl)
  choose B hB₀ hB using hfBound
  have hBound (i z) : ‖f i z‖ ≤ ∑ j, B j :=
    (hB i z).trans (Finset.single_le_sum (fun j _ => hB₀ j) (Finset.mem_univ i))
  have hΦc : HasCompactSupport (Function.uncurry Φ) := by
    let K := Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) ((∑ j, B j) + δ / 2)
    refine HasCompactSupport.intro ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _) : IsCompact K) ?_
    rintro ⟨z, w⟩ hw
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
    · have hw' : (∑ j, B j) + δ / 2 < ‖w‖ := by
        by_contra! h
        exact hw ⟨hz, by simpa [Metric.mem_closedBall, dist_zero_right] using h⟩
      change Φ z w = 0
      apply Finset.sum_eq_zero
      intro i _
      have hnorm : δ / 2 ≤ dist (w - f i z) 0 := by
        rw [dist_zero_right]
        linarith [norm_sub_norm_le w (f i z), hBound i z]
      rw [χ.zero_of_le_dist hnorm, zero_smul]
    · exact hΦS z hz w
  obtain ⟨M, hM⟩ := hΦcont.norm.bddAbove_range_of_hasCompactSupport hΦc.norm
  have hΦM (z w) : ‖Φ z w‖ ≤ M := hM (mem_range_self (z, w))
  obtain ⟨g, hg, hgS, hFixed⟩ := exists_fixed_source (R := R + 1)
    (by linarith)
    Φ (hΦcont.uniformContinuous_of_tendsto_cocompact hΦc.is_zero_at_infty) hΦS hΦM a
  let v (z) := a + Complex.cauchyGreenTransform g z - Complex.cauchyGreenTransform g 0
  have hv : Continuous v := by
    have hT : Continuous (Complex.cauchyGreenTransform g) :=
      (hasCompactSupport_of_eq_zero_off_ball hgS).continuous_convolution_right
        (ContinuousLinearMap.mul ℝ ℂ) Complex.locallyIntegrable_cauchyGreenKernel hg
    exact (hT.const_add a).sub continuous_const
  have hv0 : v 0 = a := add_sub_cancel_right _ _
  have hgU (z) (hz : z ∈ Metric.ball (0 : ℂ) r) : g z = 0 := by
    rw [hFixed]
    apply Finset.sum_eq_zero
    intro i _
    have hdi := (hfh i).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    change χ _ • barDeriv (f i) z = 0
    rw [barDeriv_eq_zero_of_differentiableAt hdi, smul_zero]
  have hvHol : DifferentiableOn ℂ v (Metric.ball 0 r) := by
    have hT := holomorphic_transform_of_zero_on hg hgS Metric.isOpen_ball hgU
    exact (hT.const_add a).sub (differentiableOn_const _)
  refine ⟨v, hvHol, hv0, fun i z => ?_⟩
  let d : ℂ → ℂ := v - f i
  let p : ℂ → ℂ := g - b i
  let q : ℂ → ℂ := fun w => p w / d w
  have hp0 (w) (hw : dist (v w) (f i w) < δ / 4) : p w = 0 := by
    change g w - b i w = 0
    rw [hFixed, hΦ i w (v w) hw, sub_self]
  have hp : Continuous p := hg.sub (hb i)
  have hd : Continuous d := hv.sub (hf i).continuous
  have hq : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : d w = 0
    · have heq : v w = f i w := sub_eq_zero.mp hw
      have hsmall : ∀ᶠ x in 𝓝 w, dist (v x) (f i x) < δ / 4 :=
        ((hv.dist (hf i).continuous).continuousAt.eventually_lt
          continuousAt_const (by rw [heq, dist_self]; positivity))
      have he : q =ᶠ[𝓝 w] (fun _ => 0) :=
        hsmall.mono fun x hx => by simp [q, hp0 x hx]
      exact continuousAt_const.congr he.symm
    · exact hp.continuousAt.div hd.continuousAt hw
  have hEq (w) : p w = q w * d w := by
    by_cases hw : d w = 0
    · have he : v w = f i w := sub_eq_zero.mp hw
      have hp' := hp0 w (by rw [he, dist_self]; positivity)
      simp [hw, hp']
    · exact (div_mul_cancel₀ _ hw).symm
  have hpS (w) (hw : w ∉ Metric.closedBall (0 : ℂ) (R + 1)) : p w = 0 := by
    have hw' : w ∉ Metric.closedBall (0 : ℂ) R :=
      fun h => hw (Metric.closedBall_subset_closedBall (by linarith) h)
    simp [p, hgS w hw, b, barDeriv_zero_off_ball (hfs i) w hw']
  have hqS (w) (hw : w ∉ Metric.closedBall (0 : ℂ) (R + 1)) : q w = 0 := by
    simp [q, hpS w hw]
  have hdEq (w) : d w = (a - Complex.cauchyGreenTransform g 0 - f i 0) +
      Complex.cauchyGreenTransform p w := by
    dsimp only [p, d, Pi.sub_apply, v]
    rw [cauchyGreen_sub hg (hb i) (hasCompactSupport_of_eq_zero_off_ball hgS)
      (hasCompactSupport_of_eq_zero_off_ball (hbS i))]
    rw [transform_barDeriv_of_const_off_ball (hf i) (hfs i) w]
    dsimp [b]
    ring
  have he := integrating_factor_for_transform hp hq hpS hqS hdEq hEq z 0
  intro hz
  have hz' : d z = 0 := sub_eq_zero.mpr hz
  rw [hz', mul_zero, eq_comm, mul_eq_zero] at he
  have hzero := he.resolve_left (Complex.exp_ne_zero _)
  change v 0 - f i 0 = 0 at hzero
  rw [hv0] at hzero
  exact ha i (sub_eq_zero.mp hzero)

private theorem zero_mem_unitDisc : (0 : ℂ) ∈ UnitDisc :=
  Metric.mem_ball_self zero_lt_one

private theorem mem_disc {z : ℂ} : z ∈ UnitDisc ↔ ‖z‖ < 1 := by
  simp [UnitDisc, Metric.mem_ball]

private theorem finite_tracks_on_ball {ι : Type*} [Finite ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) UnitDisc)
    (hsep : ∀ z ∈ UnitDisc, Function.Injective fun i => f i z)
    {r : ℝ} (hr' : r < 1) (a : ℂ) (ha : ∀ i, a ≠ f i 0) :
    ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (Metric.ball 0 r) ∧ v 0 = a ∧
      ∀ i z, z ∈ Metric.ball 0 r → v z ≠ f i z := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨fun _ => a, differentiableOn_const _, rfl, fun i z hz =>
      absurd (dist_nonneg.trans_lt (Metric.mem_ball.mp hz)) (not_lt.mpr hr)⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨r, 1, hr, hr'⟩
  let p (z : ℂ) := χ z • z
  have hp z : p z ∈ UnitDisc := by
    by_cases hz : z ∈ UnitDisc
    · apply mem_disc.mpr
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt (mem_disc.mp hz)
    · have hle : χ.rOut ≤ dist z 0 := le_of_not_gt hz
      simpa [p, χ.zero_of_le_dist hle] using zero_mem_unitDisc
  have hp0 : p 0 = 0 := smul_zero _
  have hid z (hz : z ∈ Metric.ball (0 : ℂ) r) : p z = z := by
    simp [p, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  let t i z := f i (p z)
  have ht i : ContDiff ℝ ∞ (t i) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have H := (((hf i).analyticOnNhd Metric.isOpen_ball) _ (hp z)).contDiffAt (n := ∞)
    exact (H.restrict_scalars ℝ).comp z (χ.contDiff.smul contDiff_id).contDiffAt
  have htz i z (hz : z ∉ Metric.closedBall (0 : ℂ) 1) : t i z = t i 0 := by
    have hle : χ.rOut ≤ dist z 0 := le_of_not_ge (fun h => hz (Metric.mem_closedBall.mpr h))
    simp [t, p, χ.zero_of_le_dist hle]
  have htD i : DifferentiableOn ℂ (t i) (Metric.ball 0 r) := by
    apply ((hf i).mono (Metric.ball_subset_ball hr'.le)).congr
    intro z hz
    change f i (p z) = f i z
    rw [hid z hz]
  obtain ⟨v, hv, hv0, hav⟩ := exists_trajectory_smooth_tracks t ht htz htD
    (fun z => hsep _ (hp z)) a (fun i => by simpa [t, hp0] using ha i)
  exact ⟨v, hv, hv0, fun i z hz => by simpa [t, hid z hz] using hav i z⟩

private noncomputable def period : ℂ := 2 * Real.pi * Complex.I

private noncomputable def projectLift (w : ℂ) := Complex.exp (Complex.cosh w * period)

private theorem log_on_ball {r : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hn : ∀ z ∈ Metric.ball 0 r, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r) ∧
      L 0 = Complex.log (f 0) ∧ ∀ z ∈ Metric.ball 0 r, Complex.exp (L z) = f z := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨fun _ => Complex.log (f 0), differentiableOn_const _, rfl, fun z hz =>
      absurd (dist_nonneg.trans_lt (Metric.mem_ball.mp hz)) (not_lt.mpr hr)⟩
  let U := Metric.ball (0 : ℂ) r
  have hz : (0 : ℂ) ∈ U := Metric.mem_ball_self hr
  have instContractible : ContractibleSpace U := (convex_ball _ _).contractibleSpace ⟨0, hz⟩
  obtain ⟨L, hc, hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected U from inferInstanceAs (SimplyConnectedSpace U))
    Metric.isOpen_ball hf.continuousOn (fun ⟨z, h, he⟩ => hn z h he)
  have hd : DifferentiableOn ℂ L U := by
    intro z h
    have hU := Metric.isOpen_ball.mem_nhds h
    exact (HasDerivAt.of_comp_left (hc.continuousAt hU) (Complex.hasDerivAt_exp _)
      (hf.differentiableAt hU).hasDerivAt (Complex.exp_ne_zero _)
      (Filter.mem_of_superset hU fun _ hx => hL hx)).differentiableAt.differentiableWithinAt
  refine ⟨fun z => L z - L 0 + Complex.log (f 0), (hd.sub_const _).add_const _, by simp, ?_⟩
  intro z h
  rw [Complex.exp_add, Complex.exp_sub, show Complex.exp (L z) = f z from hL h,
    show Complex.exp (L 0) = f 0 from hL hz, Complex.exp_log (hn 0 hz),
    div_mul_cancel₀ _ (hn 0 hz)]

private noncomputable def liftBase (a : ℂ) : ℂ :=
  let c := Complex.log a / period
  Complex.log (c + Complex.exp (Complex.log (c ^ 2 - 1) / 2))

private theorem lift_omitting {r : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (h0 : ∀ z ∈ Metric.ball 0 r, f z ≠ 0) (h1 : ∀ z ∈ Metric.ball 0 r, f z ≠ 1) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r) ∧ L 0 = liftBase (f 0) ∧
      ∀ z ∈ Metric.ball 0 r, projectLift (L z) = f z := by
  let U := Metric.ball (0 : ℂ) r
  have hp : period ≠ 0 := by simp [period, Real.pi_ne_zero]
  obtain ⟨l, hl, hl0, he⟩ := log_on_ball hf h0
  let c z := l z / period
  have hc : DifferentiableOn ℂ c U := hl.div_const _
  have hce z (hz : z ∈ U) : Complex.exp (c z * period) = f z := by
    simp [c, div_mul_cancel₀ _ hp, he z hz]
  have hcn z (hz : z ∈ U) : c z ^ 2 - 1 ≠ 0 := by
    intro h
    have heq : c z = 1 ∨ c z = -1 := sq_eq_one_iff.mp (sub_eq_zero.mp h)
    apply h1 z hz
    rw [← hce z hz]
    rcases heq with h | h <;> simp [h, period, Complex.exp_two_pi_mul_I, Complex.exp_neg]
  obtain ⟨m, hm, hm0, hme⟩ := log_on_ball ((hc.pow 2).sub_const 1) hcn
  let b z := Complex.exp (m z / 2)
  have hb : DifferentiableOn ℂ b U := (hm.div_const 2).cexp
  have hprod z (hz : z ∈ U) : (c z + b z) * (c z - b z) = 1 := by
    have h : b z ^ 2 = c z ^ 2 - 1 := by
      dsimp only [b]
      rw [sq, ← Complex.exp_add, show m z / 2 + m z / 2 = m z by ring, hme z hz, Pi.pow_apply]
    linear_combination -h
  obtain ⟨L, hL, hL0, hLe⟩ := log_on_ball (hc.add hb)
    (fun z hz h => by
      change c z + b z = 0 at h
      simpa [h] using hprod z hz)
  refine ⟨L, hL, ?_, fun z hz => ?_⟩
  · simp [hL0, liftBase, b, hm0, c, hl0]
  · change Complex.exp (Complex.cosh (L z) * period) = f z
    suffices Complex.cosh (L z) = c z by rw [this, hce z hz]
    rw [Complex.cosh, Complex.exp_neg, hLe z hz]
    have hh : (c z + b z)⁻¹ = c z - b z := inv_eq_of_mul_eq_one_right (hprod z hz)
    simp only [Pi.add_apply, hh]
    ring

private theorem integer_cosh_near (x : ℝ) :
    ∃ t : ℝ, ∃ k : ℤ, |t - x| ≤ 4 ∧ Real.cosh t = k := by
  let y := |x|
  let k := ⌈Real.cosh y⌉
  have h4 : 2 ≤ Real.cosh 4 := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp 4, Real.exp_pos (-4)]
  have hstep : Real.cosh y + 1 ≤ Real.cosh (y + 4) := by
    rw [Real.cosh_add]
    have hs := mul_nonneg (Real.sinh_nonneg_iff.mpr (abs_nonneg x))
      (Real.sinh_nonneg_iff.mpr (by norm_num : (0 : ℝ) ≤ 4))
    nlinarith [Real.one_le_cosh y, mul_le_mul_of_nonneg_left h4 (Real.cosh_pos y).le]
  obtain ⟨t, ht, htk⟩ := intermediate_value_Icc (show y ≤ y + 4 by linarith)
    Real.continuous_cosh.continuousOn
    (show (k : ℝ) ∈ Icc (Real.cosh y) (Real.cosh (y + 4)) from
      ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le.trans hstep⟩)
  rcases le_or_gt 0 x with hx | hx
  · refine ⟨t, k, ?_, htk⟩
    simp only [y, abs_of_nonneg hx, Set.mem_Icc] at ht
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine ⟨-t, k, ?_, by simpa using htk⟩
    simp only [y, abs_of_neg hx, Set.mem_Icc] at ht
    exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩

-- Every large disc meets the fiber over 1, so Bloch bounds the derivative of any lift avoiding it.
private theorem projection_fiber_near (w : ℂ) :
    ∃ t : ℂ, dist t w ≤ 4 + 2 * Real.pi ∧ projectLift t = 1 := by
  obtain ⟨x, m, hx, hm⟩ := integer_cosh_near w.re
  let k := ⌊w.im / (2 * Real.pi)⌋
  have hπ : 0 < 2 * Real.pi := by positivity
  have hk : (k : ℝ) * (2 * Real.pi) ≤ w.im := (le_div_iff₀ hπ).mp (Int.floor_le _)
  have hk' : w.im < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ hπ).mp (Int.lt_floor_add_one _)
  let t : ℂ := x + k * period
  refine ⟨t, ?_, ?_⟩
  · rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · simpa [t, period, Complex.mul_re, Complex.mul_im] using hx
    · have h : |(k : ℝ) * (2 * Real.pi) - w.im| ≤ 2 * Real.pi :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      simpa [t, period, Complex.mul_im, Complex.mul_re] using h
  · have he : Complex.cosh t = Complex.cosh (x : ℂ) := by
      simpa [t, period, zsmul_eq_mul] using Complex.cosh_periodic.int_mul k (x : ℂ)
    simp only [projectLift, he, ← Complex.ofReal_cosh, hm, Complex.ofReal_intCast]
    exact Complex.exp_int_mul_two_pi_mul_I m

private theorem lift_lipschitz {s R : ℝ} (hs : s < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℂ → ℂ), DifferentiableOn ℂ L (Metric.ball 0 R) →
      (∀ z ∈ Metric.ball 0 R, projectLift (L z) ≠ 1) →
      ∀ x ∈ Metric.ball 0 s, ∀ y ∈ Metric.ball 0 s, dist (L x) (L y) ≤ C * dist x y := by
  obtain ⟨B, hB, hBloch⟩ := MathlibExt.Analysis.Complex.BlochWanted.bloch
  let δ := R - s
  have hδ : 0 < δ := sub_pos.mpr hs
  let A := 4 + 2 * Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  let C := A / (B * δ)
  have hC : 0 ≤ C := div_nonneg hA.le (mul_nonneg hB.le hδ.le)
  refine ⟨C, hC, fun L hL hav => ?_⟩
  have hder (z : ℂ) (hz : z ∈ Metric.ball 0 s) : ‖deriv L z‖ ≤ C := by
    by_contra! hh
    have hN : 0 < ‖deriv L z‖ := hC.trans_lt hh
    let b : ℂ := δ * deriv L z
    have hb : ‖b‖ = δ * ‖deriv L z‖ := by simp [b, abs_of_pos hδ]
    have hb' : b ≠ 0 := norm_pos_iff.mp (hb ▸ mul_pos hδ hN)
    let p (w : ℂ) := z + δ * w
    have hp w (hw : w ∈ Metric.ball (0 : ℂ) 1) : p w ∈ Metric.ball 0 R := by
      simp only [Metric.mem_ball, dist_zero_right] at hz hw ⊢
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      have H := mul_lt_mul_of_pos_left hw hδ
      dsimp [δ] at H
      linarith
    have hd (w : ℂ) : HasDerivAt p (δ : ℂ) w := by
      simpa [p] using (((hasDerivAt_id w).const_mul (δ : ℂ)).const_add z)
    let f (w : ℂ) := L (p w) / b
    have df w (hw : w ∈ Metric.ball (0 : ℂ) 1) :
        HasDerivAt f (deriv L (p w) * δ / b) w :=
      (((hL.differentiableAt (Metric.isOpen_ball.mem_nhds (hp _ hw))).hasDerivAt.comp w
        (hd w)).div_const b)
    obtain ⟨V, c, -, hV, -, -, him⟩ := hBloch f
      (fun w hw => (df w hw).differentiableAt.differentiableWithinAt)
      (by
        rw [(df 0 zero_mem_unitDisc).deriv, show p 0 = z by simp [p], mul_comm]
        exact div_self hb')
    obtain ⟨t, ht, ht'⟩ := projection_fiber_near (c * b)
    have hlt : A < B * ‖b‖ := by
      rw [hb]
      have hh' := (div_lt_iff₀ (mul_pos hB hδ)).mp hh
      simpa only [mul_comm, mul_assoc, mul_left_comm] using hh'
    have htV : t / b ∈ f '' V := by
      rw [him, Metric.mem_ball, dist_eq_norm, show t / b - c = (t - c * b) / b by field_simp]
      rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hb')]
      simpa only [dist_eq_norm] using ht.trans_lt hlt
    obtain ⟨w, hw, he⟩ := htV
    have heq : L (p w) = t := (div_left_inj₀ hb').mp he
    exact hav _ (hp _ (hV hw)) (heq ▸ ht')
  intro x hx y hy
  simp only [dist_eq_norm]
  exact (convex_ball (0 : ℂ) s).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hL.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball hs.le hz))) hder hy hx

private theorem locallyUniform_of_joint {ι : Type*} {l : Filter ι} {g : ℂ → ℂ}
    {G : ι → ℂ → ℂ} {U : Set ℂ}
    (h : ∀ x ∈ U, Tendsto (fun p : ι × ℂ => G p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    TendstoLocallyUniformlyOn G g l U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  rcases l.eq_or_neBot with rfl | hl
  · exact fun ε _ x _ => ⟨univ, Filter.univ_mem, Filter.eventually_bot⟩
  have hc : ∀ x ∈ U, Tendsto g (𝓝[U] x) (𝓝 (g x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.mp
      (Metric.tendsto_nhds.mp (h x hx) (ε / 2) (half_pos hε))
    filter_upwards [nhdsWithin_le_nhds hpb, self_mem_nhdsWithin] with y hy hyU
    have hlim : Tendsto (fun i => G i y) l (𝓝 (g y)) :=
      (h y hyU).comp (tendsto_id.prodMk tendsto_const_nhds)
    have := le_of_tendsto (hlim.dist tendsto_const_nhds) (hpa.mono fun i hi => (hab hi hy).le)
    linarith
  intro ε hε x hx
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h x hx) (ε / 2) (half_pos hε))
  have hc' := Metric.tendsto_nhds.mp (hc x hx) (ε / 2) (half_pos hε)
  refine ⟨{y | pb y} ∩ {y | dist (g y) (g x) < ε / 2},
    Filter.inter_mem (nhdsWithin_le_nhds hpb) hc', ?_⟩
  filter_upwards [hpa] with i hi y hy
  calc dist (g y) (G i y) ≤ dist (g y) (g x) + dist (g x) (G i y) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hy.2 (by rw [dist_comm]; exact hab hi hy.1)
    _ = ε := add_halves ε

private theorem limit_lifts {ι : Type*} (u : Ultrafilter ι) (L : ι → ℂ → ℂ) (b : ℂ)
    (h0 : ∀ i, L i 0 = b)
    (hd : ∀ s < (1 : ℝ), ∀ᶠ i in (u : Filter ι), DifferentiableOn ℂ (L i) (Metric.ball 0 s))
    (ha : ∀ s < (1 : ℝ), ∀ᶠ i in (u : Filter ι),
      ∀ z ∈ Metric.ball (0 : ℂ) s, projectLift (L i z) ≠ 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g UnitDisc ∧ g 0 = b ∧ ∀ x ∈ UnitDisc,
      Tendsto (fun p : ι × ℂ => L p.1 p.2) ((u : Filter ι) ×ˢ 𝓝 x) (𝓝 (g x)) := by
  classical
  have lip (s : ℝ) (hs : s < 1) : ∃ C ≥ (0 : ℝ), ∀ᶠ i in (u : Filter ι),
      ∀ x ∈ Metric.ball (0 : ℂ) s, ∀ y ∈ Metric.ball (0 : ℂ) s,
        dist (L i x) (L i y) ≤ C * dist x y := by
    obtain ⟨R, hR, hR'⟩ := exists_between hs
    obtain ⟨C, hC, h⟩ := lift_lipschitz hR
    exact ⟨C, hC, (hd R hR').and (ha R hR') |>.mono fun i hi => h _ hi.1 hi.2⟩
  have pt (x : ℂ) (hx : x ∈ UnitDisc) :
      ∃ v : ℂ, Tendsto (fun i => L i x) (u : Filter ι) (𝓝 v) := by
    obtain ⟨s, hs, hs'⟩ := exists_between (mem_disc.mp hx)
    obtain ⟨C, -, hl⟩ := lip s hs'
    have hb : ∀ᶠ i in (u : Filter ι), L i x ∈ Metric.closedBall b (C * ‖x‖) := by
      filter_upwards [hl] with i hi
      simpa only [Metric.mem_closedBall, h0, dist_zero_right] using
        hi x (by simpa [Metric.mem_ball] using hs) 0
          (Metric.mem_ball_self ((norm_nonneg _).trans_lt hs))
    obtain ⟨v, -, hv⟩ := (isCompact_closedBall b (C * ‖x‖)).ultrafilter_le_nhds'
      (u.map (fun i => L i x)) hb
    exact ⟨v, hv⟩
  let g (x : ℂ) := if h : x ∈ UnitDisc then (pt x h).choose else 0
  have hpt x (hx : x ∈ UnitDisc) : Tendsto (fun i => L i x) (u : Filter ι) (𝓝 (g x)) := by
    simpa [g, hx] using (pt x hx).choose_spec
  have hg0 : g 0 = b := tendsto_nhds_unique (hpt 0 zero_mem_unitDisc)
    (by simp [h0])
  have joint (x : ℂ) (hx : x ∈ UnitDisc) :
      Tendsto (fun p : ι × ℂ => L p.1 p.2) ((u : Filter ι) ×ˢ 𝓝 x) (𝓝 (g x)) := by
    obtain ⟨s, hs, hs'⟩ := exists_between (mem_disc.mp hx)
    have hxs : x ∈ Metric.ball (0 : ℂ) s := by simpa [Metric.mem_ball] using hs
    obtain ⟨C, -, hC⟩ := lip s hs'
    apply ((hpt x hx).comp tendsto_fst).congr_dist
    apply squeeze_zero' (g := fun p : ι × ℂ => C * dist x p.2)
      (Eventually.of_forall fun _ => dist_nonneg)
      (eventually_prod_iff.mpr ⟨_, hC, _, Metric.isOpen_ball.mem_nhds hxs,
        fun {_} hi {_} hy => hi x hxs _ hy⟩)
    simpa using (tendsto_const_nhds (x := C)).mul
      ((tendsto_const_nhds (x := x)).dist (tendsto_snd (f := (u : Filter ι)) (g := 𝓝 x)))
  have hlim := locallyUniform_of_joint (U := UnitDisc) joint
  refine ⟨g, ?_, hg0, joint⟩
  intro x hx
  obtain ⟨s, hs, hs'⟩ := exists_between (mem_disc.mp hx)
  have hxs : x ∈ Metric.ball (0 : ℂ) s := by simpa [Metric.mem_ball] using hs
  exact (((hlim.mono (Metric.ball_subset_ball hs'.le)).differentiableOn
    (hd s hs') Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hxs)).differentiableWithinAt

private theorem extend_normalized {ι : Type*} (F : ι → ℂ → ℂ)
    (hd : ∀ i, DifferentiableOn ℂ (F i) UnitDisc)
    (hinj : ∀ z ∈ UnitDisc, Function.Injective fun i => F i z)
    (i₀ i₁ : ι) (h₀ : ∀ z ∈ UnitDisc, F i₀ z = 0) (h₁ : ∀ z ∈ UnitDisc, F i₁ z = 1)
    (a : ℂ) (ha : ∀ i, a ≠ F i 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g UnitDisc ∧ g 0 = a ∧
      ∀ i z, z ∈ UnitDisc → g z ≠ F i z := by
  classical
  let J := ℕ × Finset ι
  let ρ (j : J) : ℝ := 1 - (1 / ((j.1 : ℝ) + 1)) / 2
  have hr (j : J) : 0 < ρ j ∧ ρ j < 1 := by
    have H : (1 : ℝ) / ((j.1 : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) j.1]
    dsimp [ρ]
    constructor
    · linarith
    · have : 0 < (1 : ℝ) / ((j.1 : ℝ) + 1) := by positivity
      linarith
  let S (j : J) := insert i₀ (insert i₁ j.2)
  have approx (j : J) : ∃ L : ℂ → ℂ, L 0 = liftBase a ∧
      DifferentiableOn ℂ L (Metric.ball 0 (ρ j)) ∧ projectLift (L 0) = a ∧
      (∀ z ∈ Metric.ball 0 (ρ j), projectLift (L z) ≠ 1) ∧
      ∀ i ∈ j.2, ∀ z ∈ Metric.ball 0 (ρ j), projectLift (L z) ≠ F i z := by
    have sub : Metric.ball (0 : ℂ) (ρ j) ⊆ UnitDisc := Metric.ball_subset_ball (hr j).2.le
    obtain ⟨v, hv, hv0, hvS⟩ := finite_tracks_on_ball (fun i : S j => F i)
      (fun i => hd i) (fun z hz i k he => Subtype.ext (hinj z hz he))
      (hr j).2 a (fun i => ha i)
    have hn z (hz : z ∈ Metric.ball (0 : ℂ) (ρ j)) : v z ≠ 1 := by
      rw [← h₁ z (sub hz)]
      exact hvS ⟨i₁, by simp [S]⟩ _ hz
    obtain ⟨L, hL, hL0, hLe⟩ := lift_omitting hv (fun z hz => by
      rw [← h₀ z (sub hz)]
      exact hvS ⟨i₀, by simp [S]⟩ _ hz) hn
    refine ⟨L, hL0.trans (congrArg _ hv0), hL, (hLe 0 (Metric.mem_ball_self (hr j).1)).trans hv0,
      fun z hz => hLe z hz ▸ hn z hz, fun i hi z hz => ?_⟩
    rw [hLe _ hz]
    exact hvS ⟨i, by simp [S, hi]⟩ _ hz
  choose L hL0 hLd hLa hL1 hLS using approx
  let u := Ultrafilter.of (atTop : Filter J)
  have hj : Tendsto (fun j : J => j.1) (u : Filter J) atTop := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    exact tendsto_atTop.mpr fun n => eventually_atTop.mpr
      ⟨((n, ∅) : J), fun j hj => (show n ≤ j.1 ∧ ∅ ⊆ j.2 from hj).1⟩
  have hρ : Tendsto ρ (u : Filter J) (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hj
    simpa [ρ, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h.div_const 2)
  have eventual (s : ℝ) (hs : s < 1) : ∀ᶠ j in (u : Filter J), s < ρ j :=
    hρ.eventually_const_lt hs
  obtain ⟨l, hld, hl0, hjoint⟩ := limit_lifts u L _ hL0
    (fun s hs => (eventual s hs).mono fun j hj => (hLd j).mono (Metric.ball_subset_ball hj.le))
    (fun s hs => (eventual s hs).mono fun j hj z hz => hL1 j z (Metric.ball_subset_ball hj.le hz))
  have hproj : Differentiable ℂ projectLift := by
    unfold projectLift
    fun_prop
  let g z := projectLift (l z)
  have hg : DifferentiableOn ℂ g UnitDisc := hproj.comp_differentiableOn hld
  have hg0 : g 0 = a := by
    let j : J := (0, ∅)
    change projectLift (l 0) = a
    rw [hl0, ← hL0 j, hLa]
  refine ⟨g, hg, hg0, fun i x hx => ?_⟩
  obtain ⟨s, hs, hs'⟩ := exists_between (mem_disc.mp hx)
  let U := Metric.ball (0 : ℂ) s
  have hU : U ⊆ UnitDisc := Metric.ball_subset_ball hs'.le
  have hxs : x ∈ U := by simpa [U, Metric.mem_ball] using hs
  have hzero : (0 : ℂ) ∈ U := Metric.mem_ball_self ((norm_nonneg _).trans_lt hs)
  have hmem : ∀ᶠ j in (u : Filter J), i ∈ j.2 :=
    (eventually_atTop.mpr ⟨((0, {i}) : J), fun j hj =>
      (show 0 ≤ j.1 ∧ {i} ⊆ j.2 from hj).2 (Finset.mem_singleton_self i)⟩
      ).filter_mono (Ultrafilter.of_le _)
  let d j z := projectLift (L j z) - F i z
  have hlim : TendstoLocallyUniformlyOn d (g - F i) (u : Filter J) U := by
    apply locallyUniform_of_joint
    intro y hy
    exact ((hproj.continuous.continuousAt.tendsto.comp (hjoint y (hU hy))).sub
      (((hd i).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hU hy))).tendsto.comp
        tendsto_snd))
  have hdiff : ∀ᶠ j in (u : Filter J), DifferentiableOn ℂ (d j) U :=
    (eventual s hs').mono fun j hj => ((hproj.comp_differentiableOn (hLd j)).mono
      (Metric.ball_subset_ball hj.le)).sub ((hd i).mono hU)
  have hav : ∀ᶠ j in (u : Filter J), ∀ z ∈ U, d j z ≠ 0 :=
    ((eventual s hs').and hmem).mono fun j hj z hz => sub_ne_zero.mpr
      (hLS j i hj.2 z (Metric.ball_subset_ball hj.1.le hz))
  apply sub_ne_zero.mp
  exact hlim.ne_zero_of_exists_ne_zero hdiff Metric.isOpen_ball (convex_ball _ _).isPreconnected
    hav ⟨0, hzero, sub_ne_zero.mpr (by rw [hg0]; exact ha i)⟩ x hxs

private theorem exists_disjoint_track (T : Set (ℂ → ℂ)) (hT : ∀ f ∈ T, AnalyticOn ℂ f UnitDisc)
    (hsep : T.Pairwise (fun f g => ∀ z ∈ UnitDisc, f z ≠ g z)) (a : ℂ)
    (ha : a ∉ (fun f => f 0) '' T) :
    ∃ g : ℂ → ℂ, AnalyticOn ℂ g UnitDisc ∧ g 0 = a ∧ ∀ f ∈ T, ∀ z ∈ UnitDisc, g z ≠ f z := by
  classical
  have ha' (i : T) : a ≠ i.val 0 := fun h => ha ⟨i, i.property, h.symm⟩
  have hd (i : T) : DifferentiableOn ℂ i.val UnitDisc := (hT i i.property).differentiableOn
  have hinj (z : ℂ) (hz : z ∈ UnitDisc) : Function.Injective (fun i : T => i.val z) := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact hsep i.property j.property hn z hz he
  by_cases hn : Nontrivial T
  · obtain ⟨p, q, hpq⟩ := exists_pair_ne T
    let D := q.val - p.val
    have hD z (hz : z ∈ UnitDisc) : D z ≠ 0 :=
      sub_ne_zero.mpr (fun h => hpq (hinj _ hz h).symm)
    let N (i : T) (z : ℂ) := (i.val z - p.val z) / D z
    let A := (a - p.val 0) / D 0
    obtain ⟨v, hv, hv0, havoid⟩ := extend_normalized N
      (fun i => ((hd i).sub (hd p)).div ((hd q).sub (hd p)) hD)
      (fun z hz i j h => hinj z hz (sub_left_inj.mp ((div_left_inj₀ (hD z hz)).mp h)))
      p q (fun z _ => by simp [N]) (fun z hz => div_self (hD z hz))
      A (fun i h => ha' i (sub_left_inj.mp ((div_left_inj₀ (hD 0 zero_mem_unitDisc)).mp h)))
    let g z := p.val z + v z * D z
    have hg : DifferentiableOn ℂ g UnitDisc := (hd p).add (hv.mul ((hd q).sub (hd p)))
    refine ⟨g, (hg.analyticOnNhd Metric.isOpen_ball).analyticOn, ?_, ?_⟩
    · simp [g, hv0, A, div_mul_cancel₀ _ (hD 0 zero_mem_unitDisc)]
    · intro f hf z hz h
      apply havoid ⟨f, hf⟩ z hz
      apply (eq_div_iff (hD z hz)).mpr
      change p.val z + v z * D z = f z at h
      linear_combination h
  · by_cases hne : T.Nonempty
    · obtain ⟨p, hp⟩ := hne
      refine ⟨fun z => p z + (a - p 0), (hT p hp).add analyticOn_const, by ring, ?_⟩
      intro f hf z _ h
      have he : f = p := congrArg Subtype.val
        ((not_nontrivial_iff_subsingleton.mp hn).elim (⟨f, hf⟩ : T) ⟨p, hp⟩)
      subst f
      exact ha' ⟨p, hp⟩ (by linear_combination h)
    · exact ⟨fun _ => a, analyticOn_const, rfl, fun f hf => (hne ⟨f, hf⟩).elim⟩

private theorem conjecture_of_exists_trajectory
    (extend : ∀ (T : Set (ℂ → ℂ)), (∀ f ∈ T, AnalyticOn ℂ f UnitDisc) →
      T.Pairwise (fun f g => ∀ z ∈ UnitDisc, f z ≠ g z) →
      ∀ a ∉ (fun f => f 0) '' T, ∃ g : ℂ → ℂ,
        AnalyticOn ℂ g UnitDisc ∧ g 0 = a ∧ ∀ f ∈ T, ∀ z ∈ UnitDisc, g z ≠ f z) :
    conjecture := by
  classical
  intro E F hInj hAn hZero
  let separated (T : Set (ℂ → ℂ)) :=
    T.Pairwise (fun f g => ∀ z ∈ UnitDisc, f z ≠ g z)
  let valid : Set (Set (ℂ → ℂ)) :=
    {T | (∀ f ∈ T, AnalyticOn ℂ f UnitDisc) ∧ separated T}
  have hF : F '' E ∈ valid := by
    constructor
    · rintro _ ⟨a, ha, rfl⟩
      exact hAn a ha
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hf z hz heq
      exact hf (congrArg F (hInj z hz ha hb heq))
  have hUpper (C : Set (Set (ℂ → ℂ))) (hC : C ⊆ valid)
      (hChain : IsChain (· ⊆ ·) C) :
      ∃ U ∈ valid, ∀ S ∈ C, S ⊆ U := by
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun S hS => Set.subset_sUnion_of_mem hS⟩
    · intro f hf
      obtain ⟨S, hS, hfS⟩ := Set.mem_sUnion.mp hf
      exact (hC hS).1 f hfS
    · intro f hf g hg hne
      obtain ⟨S, hS, hfS⟩ := Set.mem_sUnion.mp hf
      obtain ⟨U, hU, hgU⟩ := Set.mem_sUnion.mp hg
      rcases hChain.total hS hU with hSU | hUS
      · exact (hC hU).2 (hSU hfS) hgU hne
      · exact (hC hS).2 hfS (hUS hgU) hne
  obtain ⟨T, hFT, hT⟩ := zorn_subset_nonempty valid (fun C hC hc _ => hUpper C hC hc) _ hF
  have hExists (a : ℂ) : ∃ f ∈ T, f 0 = a := by
    by_contra! ha
    have ha' : a ∉ (fun f => f 0) '' T := by simpa using ha
    obtain ⟨g, hgAn, hgZero, hg⟩ := extend T hT.prop.1 hT.prop.2 a ha'
    have hInsert : insert g T ∈ valid := by
      refine ⟨?_, hT.prop.2.insert ?_⟩
      · rintro f (rfl | hf)
        · exact hgAn
        · exact hT.prop.1 f hf
      · exact fun f hf _ => ⟨hg f hf, fun z hz => (hg f hf z hz).symm⟩
    have hgT : g ∈ T := hT.mem_of_prop_insert hInsert
    exact ha g hgT hgZero
  choose G hG hGZero using hExists
  refine ⟨G, ?_, fun a _ => hT.prop.1 _ (hG a), fun a _ => hGZero a, ?_⟩
  · intro z hz a _ b _ heq
    have hfg : G a = G b := by
      by_contra hne
      exact hT.prop.2 (hG a) (hG b) hne z hz heq
    rw [← hGZero a, ← hGZero b, hfg]
  · intro a ha z hz
    have hfa : F a ∈ T := hFT ⟨a, ha, rfl⟩
    have hfg : G a = F a := by
      by_contra hne
      exact hT.prop.2 (hG a) hfa hne 0 zero_mem_unitDisc
        ((hGZero a).trans (hZero a ha).symm)
    rw [hfg]

/--
**Holomorphic motions of planar sets extend to the plane.** Let $\mathbb{D}$ be the open unit
disc, $E$ a set of complex numbers and $F$ a function assigning a complex number $F(w, z)$ to
each pair of complex numbers $w, z$, such that (a) for every $z \in \mathbb{D}$ the map
$w \mapsto F(w, z)$ is injective on $E$, (b) for every $w \in E$ the map $z \mapsto F(w, z)$ is
analytic on $\mathbb{D}$, and (c) $F(w, 0) = w$ for every $w \in E$. Then there is a function
$G$ of the same kind that satisfies (a), (b) and (c) with $E$ replaced by $\mathbb{C}$ and has
$G(w, z) = F(w, z)$ for all $w \in E$ and all $z \in \mathbb{D}$.

This answers the extension problem for holomorphic motions affirmatively. It follows from
Słodkowski’s extended λ-lemma: every holomorphic motion over the unit disk extends to a
holomorphic motion of the Riemann sphere.

Source: Zbigniew
Słodkowski, Holomorphic motions and polynomial hulls, Proceedings of the American Mathematical
Society 111 (1991), 347–355, https://doi.org/10.2307/2048323. Moved from
`OpenConjectures/Analysis/AMR22Problem7082`.
-/
public theorem conjecture_holds : conjecture
    := conjecture_of_exists_trajectory exists_disjoint_track

end MathlibExt.Analysis.AMR22Problem7082Wanted
