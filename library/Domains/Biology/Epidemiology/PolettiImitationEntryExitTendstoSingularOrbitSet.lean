/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PolettiImitationEntryExit
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Convergence to the singular orbit in the Poletti imitation-dynamics model

`tendsto_singularOrbitSet` is Schecter's Theorem 1 (J. Math. Biol. 82 (2021), article 54).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PolettiImitationEntryExitWanted

open Domains.Biology.Epidemiology.PolettiImitationEntryExit
open MathlibExt.Biology.Epidemiology.SIR
open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction NNReal Topology

/-! ### Forward solutions and scaled log-odds -/

/-- A bound preserved by the forward dynamics. -/
private def InTriangle (s i : ℝ) : Prop := 0 < s ∧ 0 < i ∧ s + i ≤ 1

private theorem transmission_bounds {P : Params} (hP : P.Admissible) {x : ℝ}
    (hx : x ∈ Icc 0 1) : 0 ≤ transmission P x ∧ transmission P x ≤ P.βn := by
  have hn := hP.γ_pos.trans hP.γ_lt_βn
  have ha := hP.βa_lt_γ.trans hP.γ_lt_βn
  simp only [transmission]
  exact ⟨add_nonneg (mul_nonneg hn.le hx.1)
      (mul_nonneg hP.βa_pos.le (sub_nonneg.mpr hx.2)),
    by nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hx.2)]⟩

private theorem positive_on_Icc {f g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (g t * f t) t)
    (h0 : 0 < f 0) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < f t := by
  rw [eq_mul_exp_integral_of_hasDerivAt hg hf t ht]
  exact mul_pos h0 (Real.exp_pos _)

private theorem forward_bounds {P : Params} (hP : P.Admissible) {ρ T : ℝ}
    {S I x : ℝ → ℝ} (h₀ : InTriangle (S 0) (I 0)) (hx₀ : x 0 ∈ Ioo 0 1)
    (hS : ∀ t ∈ Icc 0 T, HasDerivAt S (susceptibleRate P (S t) (I t) (x t)) t)
    (hI : ∀ t ∈ Icc 0 T, HasDerivAt I (infectedRate P (S t) (I t) (x t)) t)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (behaviorRate P ρ (I t) (x t)) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : InTriangle (S t) (I t) ∧ x t ∈ Ioo 0 1 := by
  have hSc : ContinuousOn S (Icc 0 T) := fun u hu => (hS u hu).continuousAt.continuousWithinAt
  have hIc : ContinuousOn I (Icc 0 T) := fun u hu => (hI u hu).continuousAt.continuousWithinAt
  have hxc : ContinuousOn x (Icc 0 T) := fun u hu => (hx u hu).continuousAt.continuousWithinAt
  have hβc : ContinuousOn (fun u => transmission P (x u)) (Icc 0 T) := by
    unfold transmission
    fun_prop
  have hq : ContinuousOn (fun u => (P.βa - P.βn) * I u + ρ * payoffGap P (I u)) (Icc 0 T) := by
    unfold payoffGap
    fun_prop
  have hSp := positive_on_Icc (g := fun u => -(transmission P (x u) * I u))
    (hβc.mul hIc |>.neg)
    (fun u hu => (hS u hu).congr_deriv (by unfold susceptibleRate; ring)) h₀.1 ht
  have hIp : ∀ u ∈ Icc 0 T, 0 < I u :=
    fun u hu => positive_on_Icc (g := fun v => transmission P (x v) * S v - P.γ)
      ((hβc.mul hSc).sub continuousOn_const)
      (fun v hv => (hI v hv).congr_deriv (by unfold infectedRate; ring)) h₀.2.1 hu
  let q u := (P.βa - P.βn) * I u + ρ * payoffGap P (I u)
  have hxp := positive_on_Icc (g := fun u => (1 - x u) * q u)
    ((continuousOn_const.sub hxc).mul hq)
    (fun u hu => (hx u hu).congr_deriv (by unfold behaviorRate q; ring)) hx₀.1 ht
  have hxq := positive_on_Icc (f := fun u => 1 - x u) (g := fun u => -(x u * q u))
    ((hxc.mul hq).neg)
    (fun u hu => ((hasDerivAt_const u (1 : ℝ)).sub (hx u hu)).congr_deriv
      (by unfold behaviorRate q; ring)) (sub_pos.mpr hx₀.2) ht
  have hd : ∀ u ∈ Icc 0 T, HasDerivAt (fun v => S v + I v) (-(P.γ * I u)) u :=
    fun u hu => ((hS u hu).add (hI u hu)).congr_deriv (by unfold susceptibleRate infectedRate; ring)
  have ha : AntitoneOn (fun v => S v + I v) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hSc.add hIc) ?_ ?_
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hd u (interior_subset hu)).deriv]
      exact neg_nonpos.mpr (mul_nonneg hP.γ_pos.le (hIp u (interior_subset hu)).le)
  exact ⟨⟨hSp, hIp t ht, (ha ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans h₀.2.2⟩,
    hxp, sub_pos.mp hxq⟩

/-- The slow-time vector field in the three state variables. -/
private def field (P : Params) (ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (susceptibleRate P p.1 p.2.1 p.2.2, infectedRate P p.1 p.2.1 p.2.2,
    behaviorRate P ρ p.2.1 p.2.2)

private theorem exists_slowTime {P : Params} (hP : P.Admissible) (ρ : ℝ) {s i b : ℝ}
    (h₀ : InTriangle s i) (hb : b ∈ Ioo 0 1) :
    ∃ S I x : ℝ → ℝ, IsSolution P ρ S I x ∧ S 0 = s ∧ I 0 = i ∧ x 0 = b := by
  have hf : ContDiff ℝ 1 (field P ρ) := by
    unfold field susceptibleRate infectedRate behaviorRate transmission payoffGap
    fun_prop
  obtain ⟨J, u, hinit, -, h0J, hJc, hu, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      univ (fun p : ℝ × (ℝ × ℝ × ℝ) => field P ρ p.2) 0 (s, i, b) isOpen_univ trivial
      (hf.continuous.comp continuous_snd).continuousOn fun p _ => by
        obtain ⟨K, hK⟩ := hf.contDiffOn (s := Metric.closedBall p.2 1)
          |>.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
            (isCompact_closedBall _ _)
        refine ⟨K, univ ×ˢ Metric.closedBall p.2 1,
          prod_mem_nhds univ_mem (Metric.closedBall_mem_nhds _ one_pos), ?_⟩
        rintro _ v w ⟨⟨-, hv⟩, -⟩ ⟨⟨-, hw⟩, -⟩
        exact hK.dist_le_mul v hv w hw
  have hglobal : Ici 0 ⊆ J := by
    intro T hT
    by_contra hTJ
    let B : Set (ℝ × ℝ × ℝ) := Icc (0, 0, 0) (1, 1, 1)
    obtain ⟨⟨c, hcJ, hc⟩, -⟩ := hexit (Icc 0 T ×ˢ B)
      (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
    let t := max c 0
    have htJ : t ∈ J := by
      rcases max_choice c 0 with h | h <;> simp [t, h, hcJ, h0J]
    have ht₀ : 0 ≤ t := le_max_right _ _
    have htT : t ≤ T := by
      by_contra! h
      exact hTJ (hJc 0 h0J t htJ ⟨hT, h.le⟩)
    have hd : ∀ v ∈ Icc 0 t, HasDerivAt u (field P ρ (u v)) v :=
      fun v hv => (hu v (hJc 0 h0J t htJ hv)).2
    obtain ⟨⟨hS, hI, hSI⟩, hx⟩ := forward_bounds hP
      (show InTriangle (u 0).1 (u 0).2.1 by rw [hinit]; exact h₀)
      (show (u 0).2.2 ∈ Ioo 0 1 by rw [hinit]; exact hb)
      (fun v hv => (hd v hv).fst) (fun v hv => (hd v hv).snd.fst)
      (fun v hv => (hd v hv).snd.snd) ⟨ht₀, le_rfl⟩
    exact hc t htJ (le_max_left _ _) ⟨⟨ht₀, htT⟩,
      ⟨⟨hS.le, hI.le, hx.1.le⟩, ⟨by linarith, by linarith, hx.2.le⟩⟩⟩
  have hd := fun t (ht : 0 ≤ t) => (hu t (hglobal ht)).2
  exact ⟨fun t => (u t).1, fun t => (u t).2.1, fun t => (u t).2.2,
    ⟨fun t ht => (hd t ht).fst, fun t ht => (hd t ht).snd.fst,
      fun t ht => (hd t ht).snd.snd⟩,
      congrArg Prod.fst hinit, congrArg (fun p => p.2.1) hinit, congrArg (fun p => p.2.2) hinit⟩

/-- The log-odds of the behavior variable multiplied by the singular perturbation parameter. -/
private noncomputable def scaledLogit (ε x : ℝ) : ℝ :=
  ε * (Real.log x - Real.log (1 - x))

private theorem hasDerivAt_scaledLogit {P : Params} {ε : ℝ} (hε : 0 < ε)
    {S I x : ℝ → ℝ} (h : IsSolution P ε⁻¹ S I x) {t : ℝ} (ht : 0 ≤ t)
    (hx : x t ∈ Ioo 0 1) :
    HasDerivAt (fun u => scaledLogit ε (x u))
      (payoffGap P (I t) + ε * ((P.βa - P.βn) * I t)) t := by
  have hd := h.hasDerivAt_behavior t ht
  have hd' := (hasDerivAt_const t (1 : ℝ)).sub hd
  refine ((hd.log hx.1.ne').sub (hd'.log (sub_pos.mpr hx.2).ne') |>.const_mul ε).congr_deriv ?_
  change ε * (behaviorRate P ε⁻¹ (I t) (x t) / x t -
    (0 - behaviorRate P ε⁻¹ (I t) (x t)) / (1 - x t)) = _
  unfold behaviorRate
  field_simp [ne_of_gt hε, ne_of_gt hx.1, ne_of_gt (sub_pos.mpr hx.2)]
  ring

private theorem eq_inv_one_add_exp {ε x : ℝ} (hε : ε ≠ 0) (hx : x ∈ Ioo 0 1) :
    x = (1 + Real.exp (-(scaledLogit ε x / ε)))⁻¹ := by
  rw [scaledLogit, mul_div_cancel_left₀ _ hε, neg_sub, Real.exp_sub,
    Real.exp_log (sub_pos.mpr hx.2), Real.exp_log hx.1]
  field_simp [hx.1.ne']
  ring


/-- The sheet selected by a nonzero scaled log-odds value. -/
private def OnSide (b z : ℝ) : Prop := 0 < (2 * b - 1) * z

private theorem tendsto_of_scaledLogit {b z : ℝ} {e x : ℕ → ℝ}
    (he : ∀ k, 0 < e k) (he₀ : Tendsto e atTop (𝓝 0))
    (hx : ∀ k, x k ∈ Ioo 0 1) (hb : b = 0 ∨ b = 1)
    (hz : Tendsto (fun k => scaledLogit (e k) (x k)) atTop (𝓝 z))
    (hzb : OnSide b z) : Tendsto x atTop (𝓝 b) := by
  have aux (f : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
      (hf : ∀ k, f k ∈ Ioo 0 1)
      (hl : Tendsto (fun k => scaledLogit (e k) (f k)) atTop (𝓝 c)) :
      Tendsto f atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k => scaledLogit (e k) (f k) / e k) atTop atTop :=
      tendsto_atTop.2 fun M => by
        filter_upwards [hl.eventually_const_lt (half_lt_self hc),
          he₀.eventually_lt_const (show 0 < c / (2 * (|M| + 1)) by positivity)] with k hk hk'
        rw [le_div_iff₀ (he k)]
        have h₁ := (lt_div_iff₀ (show 0 < 2 * (|M| + 1) by positivity)).mp hk'
        have h₂ := mul_le_mul_of_nonneg_right (le_abs_self M) (he k).le
        nlinarith [mul_nonneg (he k).le (show 0 ≤ (1 : ℝ) by norm_num)]
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
    have ht : Tendsto (fun k => (1 + Real.exp (-(scaledLogit (e k) (f k) / e k)))⁻¹)
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds.add hExp).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    exact ht.congr (fun k => (eq_inv_one_add_exp (he k).ne' (hf k)).symm)
  rcases hb with rfl | rfl
  · have hc : 0 < -z := by simpa [OnSide] using hzb
    have hfx : ∀ k, 1 - x k ∈ Ioo 0 1 := fun k =>
      ⟨sub_pos.mpr (hx k).2, by linarith [(hx k).1]⟩
    have hfl : Tendsto (fun k => scaledLogit (e k) (1 - x k)) atTop (𝓝 (-z)) := by
      convert hz.neg using 1
      ext k
      simp [scaledLogit]
      ring
    simpa using (aux (fun k => 1 - x k) (-z) hc hfx hfl).const_sub 1
  · exact aux x z (by simpa [OnSide] using hzb) hx hz

/-- Pack the two slow variables and the scaled log-odds. -/
private noncomputable def lifted (ε : ℝ) (S I x : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (S t, I t, scaledLogit ε (x t))

/-- The vector field in the lifted variables, with the behavior fraction supplied separately. -/
private def liftedField (P : Params) (ε b : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (susceptibleRate P u.1 u.2.1 b, infectedRate P u.1 u.2.1 b,
    payoffGap P u.2.1 + ε * ((P.βa - P.βn) * u.2.1))

private theorem lifted_deriv {P : Params} {ε : ℝ} (he : 0 < ε) {S I x : ℝ → ℝ}
    (h : IsSolution P ε⁻¹ S I x) {t : ℝ} (ht : 0 ≤ t) (hx : x t ∈ Ioo 0 1) :
    HasDerivAt (lifted ε S I x) (liftedField P ε (x t) (lifted ε S I x t)) t :=
  (h.hasDerivAt_susceptible t ht).prodMk
    ((h.hasDerivAt_infected t ht).prodMk (hasDerivAt_scaledLogit he h ht hx))

private theorem liftedField_contDiff (P : Params) (b : ℝ) :
    ContDiff ℝ 1 (liftedField P 0 b) := by
  unfold liftedField susceptibleRate infectedRate transmission payoffGap
  fun_prop

private theorem liftedField_bounded (P : Params) :
    ∃ B : ℝ≥0, ∀ (ε b : ℝ) (u : ℝ × ℝ × ℝ),
      ε ∈ Icc 0 1 → b ∈ Icc 0 1 → u.1 ∈ Icc 0 1 → u.2.1 ∈ Icc 0 1 →
        ‖liftedField P ε b u‖ ≤ B := by
  let K : Set (ℝ × ℝ × ℝ × ℝ) := Icc (0, 0, 0, 0) (1, 1, 1, 1)
  let F (p : ℝ × ℝ × ℝ × ℝ) := liftedField P p.1 p.2.1 (p.2.2.1, p.2.2.2, 0)
  have hc : Continuous F := by
    unfold F liftedField susceptibleRate infectedRate transmission payoffGap
    fun_prop
  obtain ⟨C, hC⟩ :=
    (show IsCompact K from isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun ε b u hε hb hs hi => ?_⟩
  exact (hC (ε, b, u.1, u.2.1)
    ⟨⟨hε.1, hb.1, hs.1, hi.1⟩, ⟨hε.2, hb.2, hs.2, hi.2⟩⟩).trans (le_max_left _ _)

private theorem triangle_mem {s i : ℝ} (h : InTriangle s i) :
    s ∈ Icc 0 1 ∧ i ∈ Icc 0 1 :=
  ⟨⟨h.1.le, by linarith [h.2.1, h.2.2]⟩, ⟨h.2.1.le, by linarith [h.1, h.2.2]⟩⟩

private theorem solution_bounds {P : Params} (hP : P.Admissible) {ρ : ℝ} {S I x : ℝ → ℝ}
    (h : IsSolution P ρ S I x) (h₀ : InTriangle (S 0) (I 0)) (hx₀ : x 0 ∈ Ioo 0 1)
    {t : ℝ} (ht : 0 ≤ t) : InTriangle (S t) (I t) ∧ x t ∈ Ioo 0 1 :=
  forward_bounds hP h₀ hx₀ (fun u hu => h.hasDerivAt_susceptible u hu.1)
    (fun u hu => h.hasDerivAt_infected u hu.1)
    (fun u hu => h.hasDerivAt_behavior u hu.1) ⟨ht, le_rfl⟩

/-! ### Compactness of the lifted paths -/

private theorem exists_uniform_subsequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {T : ℝ} (hT : 0 ≤ T) {u : ℕ → ℝ → E} {B : ℝ≥0} {M : ℝ}
    (hl : ∀ k, LipschitzOnWith B (u k) (Icc 0 T)) (h0 : ∀ k, ‖u k 0‖ ≤ M) :
    ∃ v : ℝ → E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Continuous v ∧
      TendstoUniformlyOn (fun k => u (φ k)) v atTop (Icc 0 T) := by
  let A := Icc (0 : ℝ) T
  let : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (k : ℕ) : A →ᵇ E :=
    BoundedContinuousFunction.mkOfCompact ⟨fun t => u k t,
      (hl k).continuousOn.domRestrict⟩
  let K := Metric.closedBall (0 : E) (M + B * T)
  have hK : ∀ (f : A →ᵇ E), f ∈ range F → ∀ t, f t ∈ K := by
    rintro _ ⟨k, rfl⟩ t
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖u k t‖ ≤ _
    have ht := (hl k).dist_le_mul t t.2 0 ⟨le_rfl, hT⟩
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1] at ht
    calc
      ‖u k t‖ = dist (u k t) 0 := (dist_zero_right _).symm
      _ ≤ dist (u k t) (u k 0) + dist (u k 0) 0 := dist_triangle _ _ _
      _ ≤ M + B * T := by
        rw [dist_zero_right]
        linarith [h0 k, mul_le_mul_of_nonneg_left t.2.2 B.coe_nonneg]
  have heq : Equicontinuous ((↑) : range F → A → E) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro δ hδ
    refine ⟨δ / ((B : ℝ) + 1), by positivity, ?_⟩
    rintro t u htu ⟨_, k, rfl⟩
    have h := (hl k).dist_le_mul t t.2 u u.2
    exact h.trans_lt (by
      change (B : ℝ) * dist t u < δ
      rw [lt_div_iff₀ (by positivity : 0 < (B : ℝ) + 1)] at htu
      linarith [dist_nonneg (x := t) (y := u)])
  have hc := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) _
    (fun f t hf => hK f hf t) heq
  obtain ⟨g, -, φ, hφ, hg⟩ := hc.isSeqCompact (fun k => subset_closure (mem_range_self k))
  let clip (t : ℝ) : A := ⟨max 0 (min T t), ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩
  refine ⟨fun t => g (clip t), φ, hφ, g.continuous.comp (by fun_prop), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [Metric.tendsto_nhds.1 hg δ hδ] with k hk t ht
  have ht' : clip t = ⟨t, ht⟩ := Subtype.ext (by simp [clip, min_eq_right ht.2, max_eq_right ht.1])
  rw [ht']
  refine (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := F (φ k)) ⟨t, ht⟩).trans_lt ?_
  rwa [dist_comm]


private theorem integral_sub_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u f : ℕ → ℝ → E} {v g : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hu : ∀ k t, t ∈ Icc a b → HasDerivAt (u k) (f k t) t)
    (hf : ∀ k, ContinuousOn (f k) (Icc a b))
    (hbound : ∀ k t, t ∈ Icc a b → ‖f k t‖ ≤ C)
    (hg : ∀ t ∈ Ioo a b, Tendsto (fun k => f k t) atTop (𝓝 (g t)))
    (ha : Tendsto (fun k => u k a) atTop (𝓝 (v a)))
    (hb : Tendsto (fun k => u k b) atTop (𝓝 (v b))) :
    v b - v a = ∫ t in a..b, g t := by
  have hi : Tendsto (fun k => ∫ t in a..b, f k t) atTop (𝓝 (∫ t in a..b, g t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_)
      intervalIntegrable_const ?_
    · have hh : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
      exact ((hf k).mono hh).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun t ht => hbound k t (by
        rw [uIoc_of_le hab] at ht
        exact Ioc_subset_Icc_self ht)
    · filter_upwards [volume.ae_ne b] with t htb ht
      rw [uIoc_of_le hab] at ht
      exact hg t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  have he (k : ℕ) : (∫ t in a..b, f k t) = u k b - u k a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa [uIcc_of_le hab] using hu k)
      ((hf k).intervalIntegrable_of_Icc hab)
  exact tendsto_nhds_unique (hb.sub ha) (hi.congr he)

private theorem integral_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v g : ℝ → E} {a b : ℝ} (hg : Continuous g)
    (hid : ∀ t ∈ Icc a b, v t - v a = ∫ x in a..t, g x)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt v (g t) (Icc a b) t := by
  have h' := (hg.integral_hasStrictDerivAt a t).hasDerivAt.const_add (v a)
  refine h'.hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · simpa [add_comm] using sub_eq_iff_eq_add.mp (hid x hx)
  · simpa [add_comm] using sub_eq_iff_eq_add.mp (hid t ht)

/-- The limiting equations for the lifted path on a compact time interval. -/
private structure LimitEquations (P : Params) (T : ℝ) (v : ℝ → ℝ × ℝ × ℝ) : Prop where
  continuous : Continuous v
  logit_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => (v u).2.2)
    (payoffGap P (v t).2.1) (Icc 0 T) t
  derivative : ∀ {a b sheet}, 0 ≤ a → b ≤ T → a ≤ b → (sheet = 0 ∨ sheet = 1) →
    (∀ t ∈ Ioo a b, OnSide sheet (v t).2.2) →
    ∀ t ∈ Icc a b, HasDerivWithinAt v (liftedField P 0 sheet (v t)) (Icc a b) t

private theorem limitEquations {P : Params} (hP : P.Admissible)
    {e : ℕ → ℝ} (he : ∀ k, e k ∈ Ioc 0 1) (he₀ : Tendsto e atTop (𝓝 0))
    {S I x : ℕ → ℝ → ℝ} (h : ∀ k, IsSolution P (e k)⁻¹ (S k) (I k) (x k))
    (h₀ : ∀ k, InTriangle (S k 0) (I k 0)) (hx₀ : ∀ k, x k 0 ∈ Ioo 0 1)
    {T : ℝ} {v : ℝ → ℝ × ℝ × ℝ} (hvc : Continuous v)
    (hv : TendstoUniformlyOn (fun k => lifted (e k) (S k) (I k) (x k)) v atTop (Icc 0 T)) :
    LimitEquations P T v := by
  obtain ⟨B, hB⟩ := liftedField_bounded P
  let u k := lifted (e k) (S k) (I k) (x k)
  let f k t := liftedField P (e k) (x k t) (u k t)
  have hin k t (ht : 0 ≤ t) := solution_bounds hP (h k) (h₀ k) (hx₀ k) ht
  have hd k t (ht : 0 ≤ t) : HasDerivAt (u k) (f k t) t :=
    lifted_deriv (he k).1 (h k) ht (hin k t ht).2
  have hfc k : ContinuousOn (f k) (Ici 0) := by
    have huc : ContinuousOn (u k) (Ici 0) := fun t ht => (hd k t ht).continuousAt.continuousWithinAt
    have hxc : ContinuousOn (x k) (Ici 0) := fun t ht =>
      ((h k).hasDerivAt_behavior t ht).continuousAt.continuousWithinAt
    unfold f liftedField susceptibleRate infectedRate transmission payoffGap
    fun_prop
  have hnorm k t (ht : 0 ≤ t) : ‖f k t‖ ≤ (B : ℝ) :=
    hB _ _ _ ⟨(he k).1.le, (he k).2⟩ (Ioo_subset_Icc_self (hin k t ht).2)
      (triangle_mem (hin k t ht).1).1 (triangle_mem (hin k t ht).1).2
  have hval t (ht : t ∈ Icc 0 T) : Tendsto (fun k => u k t) atTop (𝓝 (v t)) :=
    hv.tendsto_at ht
  have hzval t (ht : t ∈ Icc 0 T) : Tendsto (fun k => (u k t).2.2) atTop (𝓝 (v t).2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto (v t)).comp (hval t ht)
  have hival t (ht : t ∈ Icc 0 T) : Tendsto (fun k => (u k t).2.1) atTop (𝓝 (v t).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto (v t)).comp (hval t ht)
  refine ⟨hvc, ?_, ?_⟩
  · intro t ht
    have hgc : Continuous (fun t => payoffGap P (v t).2.1) := by unfold payoffGap; fun_prop
    apply integral_derivative hgc _ ht
    intro r hr
    refine integral_sub_limit (C := (B : ℝ)) (v := fun s => (v s).2.2) hr.1
      (fun k s hs => (hd k s hs.1).snd.snd)
      (fun k => (hfc k).snd.snd.mono Icc_subset_Ici_self)
      (fun k s hs => ?_) (fun s hs => ?_)
      (hzval 0 ⟨le_rfl, hr.1.trans hr.2⟩) (hzval r hr)
    · exact ((norm_snd_le (f k s).2).trans (norm_snd_le (f k s))).trans (hnorm k s hs.1)
    · have hIt := hival s ⟨hs.1.le, hs.2.le.trans hr.2⟩
      have hg : Tendsto (fun k => payoffGap P (u k s).2.1) atTop
          (𝓝 (payoffGap P (v s).2.1)) :=
        tendsto_const_nhds.sub (hIt.const_mul _)
      simpa [f, liftedField] using hg.add (he₀.mul (hIt.const_mul (P.βa - P.βn)))
  · intro a b w ha hb hab hw hz t ht
    have hgc : Continuous (fun t => liftedField P 0 w (v t)) :=
      (liftedField_contDiff P w).continuous.comp hvc
    apply integral_derivative hgc _ ht
    intro r hr
    refine integral_sub_limit hr.1 (fun k s hs => hd k s (ha.trans hs.1))
      (fun k => (hfc k).mono fun s hs => ha.trans hs.1)
      (fun k s hs => hnorm k s (ha.trans hs.1)) (fun s hs => ?_)
      (hval a ⟨ha, hab.trans hb⟩) (hval r ⟨ha.trans hr.1, hr.2.trans hb⟩)
    have hsv := hval s ⟨ha.trans hs.1.le, hs.2.le.trans (hr.2.trans hb)⟩
    have hxs := tendsto_of_scaledLogit (fun k => (he k).1) he₀
      (fun k => (hin k s (ha.trans hs.1.le)).2) hw
      (hzval s ⟨ha.trans hs.1.le, hs.2.le.trans (hr.2.trans hb)⟩)
      (hz s ⟨hs.1, hs.2.trans_le hr.2⟩)
    have hc : Continuous (fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => liftedField P p.1 p.2.1 p.2.2) := by
      unfold liftedField susceptibleRate infectedRate transmission payoffGap
      fun_prop
    exact (hc.tendsto _).comp (he₀.prodMk_nhds (hxs.prodMk_nhds hsv))

private theorem subsequence_limitEquations {P : Params} (hP : P.Admissible)
    {e : ℕ → ℝ} (he : ∀ k, e k ∈ Ioc 0 1) (he₀ : Tendsto e atTop (𝓝 0))
    {S I x : ℕ → ℝ → ℝ} (h : ∀ k, IsSolution P (e k)⁻¹ (S k) (I k) (x k))
    {s i b : ℝ} (h₀ : InTriangle s i) (hb : b ∈ Ioo 0 1)
    (hS : ∀ k, S k 0 = s) (hI : ∀ k, I k 0 = i) (hx : ∀ k, x k 0 = b)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ v : ℝ → ℝ × ℝ × ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      v 0 = (s, i, 0) ∧ LimitEquations P T v ∧
      TendstoUniformlyOn (fun k => lifted (e (φ k)) (S (φ k)) (I (φ k)) (x (φ k)))
        v atTop (Icc 0 T) := by
  obtain ⟨B, hB⟩ := liftedField_bounded P
  have hbds k : InTriangle (S k 0) (I k 0) := by rw [hS, hI]; exact h₀
  have hxs k : x k 0 ∈ Ioo 0 1 := by rw [hx]; exact hb
  have hL k : LipschitzOnWith B (lifted (e k) (S k) (I k) (x k)) (Icc 0 T) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    · intro t ht
      exact (lifted_deriv (he k).1 (h k) ht.1
        (solution_bounds hP (h k) (hbds k) (hxs k) ht.1).2).hasDerivWithinAt
    · intro t ht
      have hd := solution_bounds hP (h k) (hbds k) (hxs k) (show 0 ≤ t from ht.1)
      exact hB _ _ _ ⟨(he k).1.le, (he k).2⟩ (Ioo_subset_Icc_self hd.2)
        (triangle_mem hd.1).1 (triangle_mem hd.1).2
  have h0 k : ‖lifted (e k) (S k) (I k) (x k) 0‖ ≤
      max ‖s‖ (max ‖i‖ ‖Real.log b - Real.log (1 - b)‖) := by
    simp only [lifted, hS, hI, hx, Prod.norm_def, scaledLogit, norm_mul,
      Real.norm_eq_abs, abs_of_pos (he k).1]
    gcongr
    simpa using mul_le_mul_of_nonneg_right (he k).2 (abs_nonneg _)
  obtain ⟨v, φ, hφ, hvc, hv⟩ := exists_uniform_subsequence hT hL h0
  have heφ : Tendsto (fun k => e (φ k)) atTop (𝓝 0) := he₀.comp hφ.tendsto_atTop
  refine ⟨v, φ, hφ, ?_, limitEquations hP (fun k => he (φ k)) heφ (fun k => h (φ k))
    (fun k => hbds (φ k)) (fun k => hxs (φ k)) hvc hv, hv⟩
  have hz : Tendsto (fun k => scaledLogit (e (φ k)) b) atTop (𝓝 0) := by
    simpa [scaledLogit] using heφ.mul_const (Real.log b - Real.log (1 - b))
  refine tendsto_nhds_unique (hv.tendsto_at ⟨le_rfl, hT⟩) ?_
  have hi : Tendsto (fun k => (i, scaledLogit (e (φ k)) b)) atTop (𝓝 (i, (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds hz
  have hs : Tendsto (fun k => (s, i, scaledLogit (e (φ k)) b)) atTop (𝓝 (s, i, (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds hi
  simpa only [lifted, hS, hI, hx] using hs


/-! ### Identification of the slow arcs -/

private theorem positive_right_of_deriv {f : ℝ → ℝ} {a d : ℝ}
    (h : HasDerivWithinAt f d (Ioi a) a) (h0 : f a = 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] a, 0 < f t := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp h
  filter_upwards [hlim.eventually (eventually_gt_nhds hd), self_mem_nhdsWithin] with t ht hta
  exact pos_of_slope_pos hta ht h0

private theorem exists_right_interval {a : ℝ} {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] a, p t) :
    ∃ b, a < b ∧ ∀ t ∈ Ioo a b, p t := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨a + δ, by linarith, fun t ht => hh (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]) ht.1⟩

private theorem icc_mem_right {a b t : ℝ} (hat : a ≤ t) (htb : t < b) :
    Icc a b ∈ 𝓝[Ici t] t := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_lt_nhds htb |>.filter_mono (nhdsWithin_le_nhds (s := Ici t) (a := t))]
    with u hu hub
  exact ⟨hat.trans hu, hub.le⟩

private theorem unique_lifted {P : Params} {a b w : ℝ} {u v : ℝ → ℝ × ℝ × ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hud : ∀ t ∈ Icc a b, HasDerivWithinAt u (liftedField P 0 w (u t)) (Icc a b) t)
    (hvd : ∀ t ∈ Icc a b, HasDerivWithinAt v (liftedField P 0 w (v t)) (Icc a b) t)
    (h₀ : u a = v a) : EqOn u v (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  let K : Set (ℝ × ℝ × ℝ) := Metric.closedBall 0 (max C D)
  obtain ⟨L, hL⟩ := (liftedField_contDiff P w).contDiffOn (s := K)
    |>.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => K) (v := fun _ => liftedField P 0 w)
    (fun _ _ => hL) hu (fun t ht => ?_) (fun t ht => ?_)
    hv (fun t ht => ?_) (fun t ht => ?_) h₀
  · exact (hud t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (icc_mem_right ht.1 ht.2)
  · exact mem_closedBall_zero_iff.mpr ((hC t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
  · exact (hvd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (icc_mem_right ht.1 ht.2)
  · exact mem_closedBall_zero_iff.mpr ((hD t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))

private theorem match_arc {P : Params} {a b T w : ℝ} {v u : ℝ → ℝ × ℝ × ℝ}
    (hv : LimitEquations P T v) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hw : w = 0 ∨ w = 1)
    (hstart : v a = u a) (hz : (v a).2.2 = 0) (hq : OnSide w (payoffGap P (v a).2.1))
    (hud : ∀ t ∈ Icc a b, HasDerivAt u (liftedField P 0 w (u t)) t)
    (hu : ∀ t ∈ Ioo a b, OnSide w (u t).2.2) :
    EqOn v u (Icc a b) := by
  have hac : a < T := hab.trans_le hb
  have hd := (hv.logit_deriv a ⟨ha, hac.le⟩).mono_of_mem_nhdsWithin
    (icc_mem_right ha hac)
  have hnear := positive_right_of_deriv ((hd.const_mul (2 * w - 1)).mono Ioi_subset_Ici_self)
    (by simp [hz]) hq
  obtain ⟨r, har, hr⟩ := exists_right_interval hnear
  let A := {c ∈ Icc a b | ∀ t ∈ Ioo a c, OnSide w (v t).2.2}
  have hmin : min r b ∈ A :=
    ⟨⟨le_min har.le hab.le, min_le_right _ _⟩,
      fun t ht => hr t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
  have hA : A.Nonempty := ⟨_, hmin⟩
  have hBd : BddAbove A := ⟨b, fun c hc => hc.1.2⟩
  let c := sSup A
  have hac' : a < c := (lt_min har hab).trans_le (le_csSup hBd hmin)
  have hcb : c ≤ b := csSup_le hA fun _ hd => hd.1.2
  have hsg t (ht : t ∈ Ioo a c) : OnSide w (v t).2.2 := by
    obtain ⟨r', hr', htr⟩ := (lt_csSup_iff hBd hA).mp ht.2
    exact hr'.2 t ⟨ht.1, htr⟩
  have heq := unique_lifted hv.continuous.continuousOn
    (fun t ht => (hud t ⟨ht.1, ht.2.trans hcb⟩).continuousAt.continuousWithinAt)
    (hv.derivative ha (hcb.trans hb) hac'.le hw hsg)
    (fun t ht => (hud t ⟨ht.1, ht.2.trans hcb⟩).hasDerivWithinAt) hstart
  suffices h : c = b by simpa only [h] using heq
  by_contra! h
  have hcb' := lt_of_le_of_ne hcb h
  have hp : OnSide w (v c).2.2 := by rw [heq ⟨hac'.le, le_rfl⟩]; exact hu c ⟨hac', hcb'⟩
  have hc : Continuous (fun t => (2 * w - 1) * (v t).2.2) := by
    have := hv.continuous
    fun_prop
  obtain ⟨δ, hδ, hp'⟩ :=
    Metric.eventually_nhds_iff.mp ((hc.tendsto c).eventually (eventually_gt_nhds hp))
  let r' := min (c + δ) b
  have hcr' : c < r' := lt_min (by linarith) hcb'
  have hr'A : r' ∈ A := by
    refine ⟨⟨hac'.le.trans hcr'.le, min_le_right _ _⟩, fun t ht => ?_⟩
    by_cases htc : t < c
    · exact hsg t ⟨ht.1, htc⟩
    · exact hp' (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp htc))]
        linarith [ht.2.trans_le (min_le_left (c + δ) b)])
  exact (not_lt_of_ge (le_csSup hBd hr'A)) hcr'

/-- A slow arc with its running payoff integral, translated to its starting time. -/
private noncomputable def arc (P : Params) (S I : ℝ → ℝ) (a t : ℝ) : ℝ × ℝ × ℝ :=
  (S (t - a), I (t - a), ∫ u in (0 : ℝ)..(t - a), payoffGap P (I (max 0 u)))

private theorem arc_logit {P : Params} {S I : ℝ → ℝ} {a t : ℝ} (ht : a ≤ t) :
    (arc P S I a t).2.2 = entryExitAltered P I (t - a) := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (sub_nonneg.mpr ht)] at hu
  simp only [max_eq_right hu.1]

private theorem arc_logit_deriv {P : Params} {S I : ℝ → ℝ} {w a t : ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => w)) (ht : a ≤ t) :
    HasDerivAt (fun u => (arc P S I a u).2.2) (payoffGap P (I (t - a))) t := by
  have hc : ContinuousOn I (Ici 0) :=
    fun u hu => (h.hasDerivAt_infected u hu).continuousAt.continuousWithinAt
  have hc' : Continuous (fun u => I (max 0 u)) :=
    hc.comp_continuous (by fun_prop) fun u => le_max_left 0 u
  have hg : Continuous (fun u => payoffGap P (I (max 0 u))) :=
    continuous_const.sub (continuous_const.mul hc')
  have hd := (hasDerivAt_id t).sub_const a
  have hh := (hg.integral_hasStrictDerivAt 0 (t - a)).hasDerivAt.comp t hd
  have ht' := sub_nonneg.mpr ht
  simpa only [Function.comp_def, id_eq, mul_one, max_eq_right ht', arc] using hh

private theorem arc_deriv {P : Params} {S I : ℝ → ℝ} {w a t : ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => w)) (ht : a ≤ t) :
    HasDerivAt (arc P S I a) (liftedField P 0 w (arc P S I a t)) t := by
  have ht' := sub_nonneg.mpr ht
  have hd := (hasDerivAt_id t).sub_const a
  change HasDerivAt (fun u => arc P S I a u) _ t
  simpa only [Function.comp_def, id_eq, mul_one, liftedField, arc, zero_mul, add_zero]
    using ((h.hasDerivAt_susceptible (t - a) ht').comp t hd).prodMk
      (((h.hasDerivAt_infected (t - a) ht').comp t hd).prodMk (arc_logit_deriv h ht))

private theorem arc_side {P : Params} {S I : ℝ → ℝ} {w a t : ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => w)) (hw : OnSide w (payoffGap P (I 0))) (ht : a < t)
    (hne : ∀ r ∈ Ioc 0 (t - a), entryExitAltered P I r ≠ 0) :
    OnSide w (arc P S I a t).2.2 := by
  let f u := (2 * w - 1) * (arc P S I a u).2.2
  have hd u (hu : a ≤ u) :
      HasDerivAt f ((2 * w - 1) * payoffGap P (I (u - a))) u := by
    exact (arc_logit_deriv h hu).const_mul _
  have hfa : f a = 0 := by simp [f, arc]
  have hd₀ : HasDerivAt f ((2 * w - 1) * payoffGap P (I 0)) a := by simpa using hd a le_rfl
  obtain ⟨r, hr, hra⟩ := exists_right_interval (positive_right_of_deriv
    hd₀.hasDerivWithinAt hfa hw)
  obtain ⟨q, hq₁, hq₂⟩ := exists_between (lt_min hr ht)
  have hq := hra q ⟨hq₁, hq₂.trans_le (min_le_left _ _)⟩
  change 0 < f t
  by_contra! hft
  have hqt := hq₂.trans_le (min_le_right _ _)
  have hfc : ContinuousOn f (Icc q t) :=
    fun u hu => (hd u (hq₁.le.trans hu.1)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hs₀⟩ := intermediate_value_Icc' hqt.le hfc
    (show 0 ∈ Icc (f t) (f q) from ⟨hft, hq.le⟩)
  have hne' := hne (s - a) ⟨by linarith [hs.1], sub_le_sub_right hs.2 _⟩
  have hw' : 2 * w - 1 ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hq)).1
  exact hne' ((mul_eq_zero.mp (by
    simpa only [f, arc_logit (hq₁.le.trans hs.1)] using hs₀)).resolve_left hw')

private theorem arc_exit_side {P : Params} {S I : ℝ → ℝ} {w t : ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => w)) (hw : w = 0 ∨ w = 1)
    (hstart : OnSide w (payoffGap P (I 0))) (hex : IsExitTime P I t)
    (hgap : payoffGap P (I t) ≠ 0) :
    OnSide (1 - w) (payoffGap P (I t)) := by
  let f u := (2 * w - 1) * (arc P S I 0 u).2.2
  have hft : f t = 0 := by simp [f, arc_logit hex.1.le, hex.2.1]
  have hd : HasDerivAt f ((2 * w - 1) * payoffGap P (I t)) t := by
    simpa only [sub_zero] using (arc_logit_deriv h (a := 0) hex.1.le).const_mul (2 * w - 1)
  have hn : ¬ 0 < (2 * w - 1) * payoffGap P (I t) := by
    intro hp
    have hl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hd.hasDerivWithinAt
    have hev : ∀ᶠ s in 𝓝[<] t, False := by
      filter_upwards [hl.eventually (eventually_gt_nhds hp), Ioo_mem_nhdsLT hex.1]
        with s hs hs'
      have hneg := neg_of_slope_pos hs'.2 hs hft
      have hpos : 0 < f s := arc_side h hstart hs'.1 fun r hr =>
        hex.2.2 r ⟨hr.1, hr.2.trans_lt (by simpa using hs'.2)⟩
      exact (not_lt_of_ge hpos.le) hneg
    exact (show (𝓝[<] t).NeBot by infer_instance).ne (eventually_false_iff_eq_bot.mp hev)
  have hne : (2 * w - 1) * payoffGap P (I t) ≠ 0 := by
    rcases hw with rfl | rfl <;> norm_num [hgap]
  unfold OnSide
  nlinarith [lt_of_le_of_ne (not_lt.mp hn) hne]

private theorem sheet_succ (P : Params) (i : ℝ) (j : ℕ) :
    sheet P i (j + 1) = 1 - sheet P i j := by
  classical
  by_cases hi : i < threshold P <;> by_cases hj : Even j <;>
    simp [sheet, Nat.even_add_one, hi, hj]

/-- Elapsed slow time at the beginning of the (j)-th arc. -/
private noncomputable def startTime (τ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, τ k

private theorem startTime_succ (τ : ℕ → ℝ) (j : ℕ) :
    startTime τ (j + 1) = startTime τ j + τ j := Finset.sum_range_succ τ j

private theorem startTime_lt {τ : ℕ → ℝ} {n : ℕ} (hτ : ∀ j < n, 0 < τ j) {j k : ℕ}
    (hjk : j < k) (hk : k ≤ n) : startTime τ j < startTime τ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [startTime_succ]
    have hp := hτ k (by omega)
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with rfl | hj
    · linarith
    · linarith [ih hj (by omega)]

private theorem initial_side {P : Params} (hP : P.Admissible) {i : ℝ} (hi : i ≠ threshold P) :
    OnSide (sheet P i 0) (payoffGap P i) := by
  rcases hi.lt_or_gt with hl | hl
  · simpa [OnSide, sheet, hl] using hP.payoffGap_pos_iff.mpr hl
  · simpa [OnSide, sheet, not_lt.mpr hl.le] using neg_pos.mpr (hP.payoffGap_neg_iff.mpr hl)

private theorem identify_limit {P : Params} (hP : P.Admissible) {s i : ℝ}
    (hi : i ≠ threshold P) {n : ℕ} {S I : ℕ → ℝ → ℝ} {τ : ℕ → ℝ}
    (hsing : IsSingularOrbit P s i n S I τ) (hdeg : ∀ j < n, I j (τ j) ≠ threshold P)
    {T : ℝ} (hT : startTime τ n < T) {v : ℝ → ℝ × ℝ × ℝ}
    (hv : LimitEquations P T v) (hinit : v 0 = (s, i, 0)) :
    (∀ j < n, EqOn v (arc P (S j) (I j) (startTime τ j))
      (Icc (startTime τ j) (startTime τ (j + 1)))) ∧
    EqOn v (arc P (S n) (I n) (startTime τ n)) (Icc (startTime τ n) T) ∧
    (∀ j ≤ n, ∀ t ∈ Ioo (startTime τ j)
        (if j < n then startTime τ (j + 1) else T), OnSide (sheet P i j) (v t).2.2) := by
  have hτ j (hj : j < n) := (hsing.isExitTime j hj).1
  have ht0 : startTime τ 0 = 0 := by simp [startTime]
  have hmono : MonotoneOn (startTime τ) (Iic n) := by
    intro j hj k hk hjk
    exact (eq_or_lt_of_le hjk).elim (fun h => h ▸ le_rfl)
      (fun h => (startTime_lt hτ h hk).le)
  have htn j (hj : j ≤ n) := hmono hj (self_mem_Iic (a := n)) hj
  have hnonneg j (hj : j ≤ n) : 0 ≤ startTime τ j :=
    ht0 ▸ hmono (Nat.zero_le n) hj (Nat.zero_le j)
  have hgap (r : ℝ) (hr : r ≠ threshold P) : payoffGap P r ≠ 0 := by
    intro he
    exact hr ((critical_iff hP (x := (1 / 2 : ℝ))).mp (by rw [he, mul_zero]) |>.resolve_left
      (by norm_num) |>.resolve_left (by norm_num))
  have init j (hj : j ≤ n) :
      v (startTime τ j) = (S j 0, I j 0, 0) ∧ OnSide (sheet P i j) (payoffGap P (I j 0)) := by
    induction j with
    | zero =>
      refine ⟨by rw [ht0, hinit, hsing.start.1, hsing.start.2], ?_⟩
      rw [hsing.start.2]
      exact initial_side hP hi
    | succ j ih =>
      have hj' : j < n := by omega
      obtain ⟨h₀, hW⟩ := ih hj'.le
      have hsol := hsing.isSlowLimitSolution j hj'.le
      have hex := hsing.isExitTime j hj'
      have hpos : startTime τ j < startTime τ (j + 1) := startTime_lt hτ (by omega) hj
      have hEq := match_arc hv (hnonneg j hj'.le) hpos ((htn _ hj).trans hT.le)
        (sheet_eq_zero_or_one P i j)
        (by simpa [arc] using h₀) (by simp [h₀]) (by simpa [h₀] using hW)
        (fun t ht => arc_deriv hsol ht.1)
        (fun t ht => arc_side hsol hW ht.1 fun r hr => hex.2.2 r
          ⟨hr.1, hr.2.trans_lt (by rw [startTime_succ] at ht; linarith [ht.2])⟩)
      refine ⟨?_, ?_⟩
      · have h := hEq ⟨hpos.le, le_rfl⟩
        have ha' : startTime τ (j + 1) - startTime τ j = τ j := by rw [startTime_succ]; ring
        have hh := arc_logit (P := P) (S := S j) (I := I j) hpos.le
        rw [ha', hex.2.1] at hh
        rw [(hsing.succ j hj').1, (hsing.succ j hj').2, h]
        exact Prod.ext (congrArg (S j) ha') (Prod.ext (congrArg (I j) ha') hh)
      · rw [sheet_succ, (hsing.succ j hj').2]
        exact arc_exit_side hsol (sheet_eq_zero_or_one _ _ _) hW hex (hgap _ (hdeg j hj'))
  have hmatch j (hj : j ≤ n) (b : ℝ) (hjb : startTime τ j < b) (hbT : b ≤ T)
      (hnz : ∀ r ∈ Ioo 0 (b - startTime τ j), entryExitAltered P (I j) r ≠ 0) :
      EqOn v (arc P (S j) (I j) (startTime τ j)) (Icc (startTime τ j) b) ∧
        ∀ t ∈ Ioo (startTime τ j) b, OnSide (sheet P i j) (v t).2.2 := by
    obtain ⟨h₀, hw⟩ := init j hj
    have hsol := hsing.isSlowLimitSolution j hj
    have hp t (ht : t ∈ Ioo (startTime τ j) b) :
        OnSide (sheet P i j) (arc P (S j) (I j) (startTime τ j) t).2.2 :=
      arc_side hsol hw ht.1 fun r hr => hnz r ⟨hr.1, hr.2.trans_lt (sub_lt_sub_right ht.2 _)⟩
    have hEq := match_arc hv (hnonneg j hj) hjb hbT (sheet_eq_zero_or_one P i j)
      (by simpa [arc] using h₀) (by simp [h₀]) (by simpa [h₀] using hw)
      (fun t ht => arc_deriv hsol ht.1) hp
    exact ⟨hEq, fun t ht => by rw [hEq (Ioo_subset_Icc_self ht)]; exact hp t ht⟩
  have hbefore j (hj : j < n) := hmatch j hj.le (startTime τ (j + 1))
    (startTime_lt hτ (Nat.lt_succ_self j) (by omega)) ((htn _ (by omega)).trans hT.le)
    (fun r hr => (hsing.isExitTime j hj).2.2 r
      (by simpa [startTime_succ, add_sub_cancel_left] using hr))
  have hlast := hmatch n le_rfl T hT le_rfl fun r hr => hsing.last_ne_zero r hr.1
  refine ⟨fun j hj => (hbefore j hj).1, hlast.1, fun j hj => ?_⟩
  by_cases h : j < n
  · simpa only [ite_eq_left h] using (hbefore j h).2
  · obtain rfl : j = n := by omega
    simpa only [ite_eq_right h] using hlast.2


/-! ### Estimates on the final sheet -/

private theorem antitone_on_Ici_of_deriv {f f' : ℝ → ℝ} {a : ℝ}
    (h : ∀ t, a ≤ t → HasDerivAt f (f' t) t) (hn : ∀ t, a < t → f' t ≤ 0) :
    AntitoneOn f (Ici a) := by
  have hm := monotoneOn_Ici_of_hasDerivAt (fun t ht => (h t ht).neg)
    (fun t ht => neg_nonneg.mpr (hn t ht))
  exact fun t ht u hu htu => neg_le_neg_iff.mp (hm ht hu htu)

private theorem arc_initial_triangle {P : Params} (hP : P.Admissible)
    {s i : ℝ} {n : ℕ} {S I : ℕ → ℝ → ℝ} {τ : ℕ → ℝ}
    (hs : IsSingularOrbit P s i n S I τ) (h₀ : InTriangle s i) {j : ℕ} (hj : j ≤ n) :
    InTriangle (S j 0) (I j 0) := by
  induction j with
  | zero => simpa [hs.start.1, hs.start.2] using h₀
  | succ j ih =>
    have hj' : j < n := by omega
    have hw := sheet_eq_zero_or_one P i j
    have h := (isSlowLimitSolution_const_iff P hw).mp (hs.isSlowLimitSolution j hj'.le)
    have h₁ := ih hj'.le
    have hSI : 0 ≤ 1 - S j 0 - I j 0 := by linarith [h₁.2.2]
    have ht := (hs.isExitTime j hj').1.le
    have hsp := (h.susceptible_pos_iff ht).mpr h₁.1
    have hip := (h.infected_pos_iff ht).mpr h₁.2.1
    have hr := (h.nonneg hP.γ_pos.le h₁.1.le h₁.2.1.le hSI ht).2.2
    rw [(hs.succ j hj').1, (hs.succ j hj').2]
    exact ⟨hsp, hip, by linarith⟩

private theorem normal_limit {P : Params} (hP : P.Admissible) {S I : ℝ → ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => 1)) (h₀ : InTriangle (S 0) (I 0))
    {Sf : ℝ} (hSf : Tendsto S atTop (𝓝 Sf)) :
    Tendsto I atTop (𝓝 0) ∧ P.βn * Sf < P.γ := by
  have hp := hP.γ_pos.trans hP.γ_lt_βn
  have hb : 0 ≤ transmission P 1 := by simpa using hp.le
  obtain ⟨_, _, hIL⟩ := h.exists_tendsto (Or.inr rfl) hb hP.γ_pos h₀.1.le h₀.2.1.le h₀.2.2
  refine ⟨hIL, ?_⟩
  have hsir := (isSlowLimitSolution_const_iff P (Or.inr rfl)).mp h
  have hR₀ : 0 ≤ (fun t => 1 - S t - I t) 0 := by linarith [h₀.2.2]
  have ha := hsir.antitoneOn_susceptible hb hP.γ_pos.le zero_le_one h₀.1.le h₀.2.1.le hR₀
  by_contra! hbad
  have hmono : MonotoneOn I (Ici 0) := by
    apply monotoneOn_Ici_of_hasDerivAt h.hasDerivAt_infected
    intro t ht
    have hS : Sf ≤ S t := le_of_tendsto hSf (eventually_atTop.2
      ⟨t, fun u hu => ha ht.le (ht.le.trans hu) hu⟩)
    have hI := (hsir.infected_pos_iff ht.le).mpr h₀.2.1
    have hg : 0 ≤ P.βn * S t - P.γ := by nlinarith [mul_le_mul_of_nonneg_left hS hp.le]
    simpa only [infectedRate, transmission_one, sub_mul] using mul_nonneg hg hI.le
  have hh : ∀ᶠ t in atTop, I 0 ≤ I t :=
    (eventually_ge_atTop 0).mono fun t ht => hmono self_mem_Ici ht ht
  exact h₀.2.1.not_ge (ge_of_tendsto hIL hh)

/-- For admissible `P` and a slow solution at rate `1/ε` with `0 < ε ≤ 1`, at any `t ≥ 0`
with `0 < x(t) < 1` and `0 ≤ I(t) ≤ infectedCutoff P`, the derivative of the scaled log-odds
is at least `P.k / 2 > 0`. -/
private noncomputable def infectedCutoff (P : Params) : ℝ :=
  P.k / (2 * (P.mn - P.ma + (P.βn - P.βa)))

private theorem infectedCutoff_pos {P : Params} (hP : P.Admissible) :
    0 < infectedCutoff P := by
  have h₁ := sub_pos.mpr hP.ma_lt_mn
  have h₂ := sub_pos.mpr (hP.βa_lt_γ.trans hP.γ_lt_βn)
  exact div_pos hP.k_pos (by positivity)

private theorem payoff_tail {P : Params} (hP : P.Admissible) {ε i : ℝ}
    (he : ε ∈ Ioc 0 1) (hi : i ∈ Icc 0 (infectedCutoff P)) :
    P.k / 2 ≤ payoffGap P i + ε * ((P.βa - P.βn) * i) := by
  have hm := sub_pos.mpr hP.ma_lt_mn
  have hb := sub_pos.mpr (hP.βa_lt_γ.trans hP.γ_lt_βn)
  have hD : 0 < 2 * (P.mn - P.ma + (P.βn - P.βa)) := by positivity
  have hv := (le_div_iff₀ hD).mp hi.2
  have h₁ := mul_nonneg (sub_nonneg.mpr he.2) (mul_nonneg hb.le hi.1)
  unfold payoffGap
  nlinarith

/-- Control of the forward orbit once it is sufficiently close to the final equilibrium. -/
private theorem tail_estimate {P : Params} (hP : P.Admissible) {ε : ℝ} (he : ε ∈ Ioc 0 1)
    {S I x : ℝ → ℝ} (h : IsSolution P ε⁻¹ S I x) (h₀ : InTriangle (S 0) (I 0))
    (hx₀ : x 0 ∈ Ioo 0 1) {T d : ℝ} (hT : 0 ≤ T) (hd : 0 < d)
    (hST : P.βn * S T ≤ P.γ - d) (hIT : I T ≤ infectedCutoff P) :
    (∀ t, T ≤ t → 0 ≤ S T - S t ∧ S T - S t ≤ P.βn / d * I T ∧
      I t ≤ I T ∧ x T ≤ x t) ∧
    ∃ F, Tendsto (fun t => (S t, I t, x t)) atTop (𝓝 (F, 0, 1)) ∧
      0 ≤ S T - F ∧ S T - F ≤ P.βn / d * I T := by
  have hβ := hP.γ_pos.trans hP.γ_lt_βn
  have hin t (ht : 0 ≤ t) := solution_bounds hP h h₀ hx₀ ht
  have htx t (ht : 0 ≤ t) := transmission_bounds hP (Ioo_subset_Icc_self (hin t ht).2)
  have hSa : AntitoneOn S (Ici 0) :=
    antitone_on_Ici_of_deriv h.hasDerivAt_susceptible fun t ht =>
      neg_nonpos.mpr (mul_nonneg (mul_nonneg (htx t ht.le).1 (hin t ht.le).1.1.le)
        (hin t ht.le).1.2.1.le)
  have hId t (ht : T ≤ t) :
      HasDerivAt I ((transmission P (x t) * S t - P.γ) * I t) t :=
    (h.hasDerivAt_infected t (hT.trans ht)).congr_deriv (by unfold infectedRate; ring)
  have hIle t (ht : T ≤ t) : (transmission P (x t) * S t - P.γ) * I t ≤ -(d * I t) := by
    have hp := hin t (hT.trans ht)
    have h₁ := mul_le_mul_of_nonneg_right (htx t (hT.trans ht)).2 hp.1.1.le
    have h₂ := mul_le_mul_of_nonneg_left (hSa hT (hT.trans ht) ht) hβ.le
    calc
      _ ≤ (-d) * I t := mul_le_mul_of_nonneg_right (by linarith) hp.1.2.1.le
      _ = _ := neg_mul _ _
  have hIa : AntitoneOn I (Ici T) :=
    antitone_on_Ici_of_deriv hId fun t ht => (hIle t ht.le).trans
      (neg_nonpos.mpr (mul_nonneg hd.le (hin t (hT.trans ht.le)).1.2.1.le))
  have hZ t (ht : T ≤ t) :=
    hasDerivAt_scaledLogit he.1 h (hT.trans ht) (hin t (hT.trans ht)).2
  have hzle t (ht : T ≤ t) : P.k / 2 ≤ payoffGap P (I t) + ε * ((P.βa - P.βn) * I t) :=
    payoff_tail hP he ⟨(hin t (hT.trans ht)).1.2.1.le,
      (hIa self_mem_Ici ht ht).trans hIT⟩
  have hxM : MonotoneOn x (Ici T) := by
    apply monotoneOn_Ici_of_hasDerivAt (fun t ht => h.hasDerivAt_behavior t (hT.trans ht))
    intro t ht
    have hxt := (hin t (hT.trans ht.le)).2
    have hq : 0 ≤ payoffGap P (I t) + ε * ((P.βa - P.βn) * I t) :=
      (half_pos hP.k_pos).le.trans (hzle t ht.le)
    have heq : behaviorRate P ε⁻¹ (I t) (x t) =
        x t * (1 - x t) * ((payoffGap P (I t) + ε * ((P.βa - P.βn) * I t)) / ε) := by
      unfold behaviorRate
      field_simp [he.1.ne']
      ring
    rw [heq]
    exact mul_nonneg (mul_nonneg hxt.1.le (sub_nonneg.mpr hxt.2.le)) (div_nonneg hq he.1.le)
  have hD : MonotoneOn (fun t => S t - (P.βn / d) * I t) (Ici T) := by
    refine monotoneOn_Ici_of_hasDerivAt
      (fun t ht => (h.hasDerivAt_susceptible t (hT.trans ht)).sub
        ((hId t ht).const_mul (P.βn / d))) fun t ht => ?_
    have hi := hin t (hT.trans ht.le)
    have h₁ : transmission P (x t) * S t ≤ P.βn :=
      (mul_le_mul_of_nonneg_right (htx t (hT.trans ht.le)).2 hi.1.1.le).trans
        (mul_le_of_le_one_right hβ.le (triangle_mem hi.1).1.2)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hi.1.2.1.le
    have h₃ := mul_le_mul_of_nonneg_left (hIle t ht.le) (div_nonneg hβ.le hd.le)
    have hcancel : P.βn / d * -(d * I t) = -(P.βn * I t) := by field_simp
    rw [hcancel] at h₃
    unfold susceptibleRate
    linarith
  have hOsc t (ht : T ≤ t) : 0 ≤ S T - S t ∧ S T - S t ≤ P.βn / d * I T ∧
      I t ≤ I T ∧ x T ≤ x t := by
    refine ⟨sub_nonneg.mpr (hSa hT (hT.trans ht) ht), ?_,
      hIa self_mem_Ici ht ht, hxM self_mem_Ici ht ht⟩
    linarith [hD self_mem_Ici ht ht, mul_nonneg (div_nonneg hβ.le hd.le)
      (hin t (hT.trans ht)).1.2.1.le]
  refine ⟨hOsc, ?_⟩
  let L := ⨅ t : Ici (0 : ℝ), S t
  have hSL : Tendsto S atTop (𝓝 L) :=
    tendsto_comp_val_Ici_atTop.1 (tendsto_atTop_ciInf (antitoneOn_iff_antitone.1 hSa)
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (hin t t.2).1.1.le⟩)
  have hIaExp : AntitoneOn (fun t => I t * Real.exp (d * (t - T))) (Ici T) := by
    refine antitone_on_Ici_of_deriv (fun t ht =>
      (hId t ht).mul (((hasDerivAt_id t).sub_const T).const_mul d |>.exp)) fun t ht => ?_
    have h₁ := mul_le_mul_of_nonneg_right (hIle t ht.le) (Real.exp_nonneg (d * (t - T)))
    dsimp
    linarith
  have hIexp t (ht : T ≤ t) : I t ≤ I T * Real.exp (-(d * (t - T))) := by
    have hh := hIaExp self_mem_Ici ht ht
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hh
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hh
  have hexp : Tendsto (fun t : ℝ => I T * Real.exp (-(d * (t - T)))) atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hd)
    simpa [sub_eq_add_neg, Function.comp_def] using hl.const_mul (I T)
  have hIL : Tendsto I atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      ((eventually_ge_atTop T).mono fun t ht => (hin t (hT.trans ht)).1.2.1.le)
      ((eventually_ge_atTop T).mono hIexp)
  have hza : MonotoneOn (fun t => scaledLogit ε (x t) - P.k / 2 * t) (Ici T) :=
    monotoneOn_Ici_of_hasDerivAt
      (fun t ht => (hZ t ht).sub ((hasDerivAt_id t).const_mul (P.k / 2)))
      (fun t ht => by simpa using sub_nonneg.mpr (hzle t ht.le))
  have hzt : Tendsto (fun t => scaledLogit ε (x t)) atTop atTop := by
    refine tendsto_atTop_mono' _ ((eventually_ge_atTop T).mono fun t ht => ?_)
      (tendsto_atTop_add_const_right atTop (scaledLogit ε (x T) - P.k / 2 * T)
        (tendsto_id.const_mul_atTop (half_pos hP.k_pos)))
    have hh := hza self_mem_Ici ht ht
    dsimp at hh ⊢
    linarith
  have heZ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hzt.atTop_div_const he.1)
  have hxl : Tendsto x atTop (𝓝 1) := by
    have hh : Tendsto (fun t => (1 + Real.exp (-(scaledLogit ε (x t) / ε)))⁻¹)
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds.add heZ).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    exact hh.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      (eq_inv_one_add_exp he.1.ne' (hin t ht).2).symm)
  refine ⟨L, hSL.prodMk_nhds (hIL.prodMk_nhds hxl), ?_, ?_⟩
  · exact ge_of_tendsto (tendsto_const_nhds.sub hSL)
      ((eventually_ge_atTop T).mono fun t ht => (hOsc t ht).1)
  · exact le_of_tendsto (tendsto_const_nhds.sub hSL)
      ((eventually_ge_atTop T).mono fun t ht => (hOsc t ht).2.1)


/-! ### Finite-time orbit approximation -/

/-- Project a lifted state to the physical state with the specified behavior fraction. -/
private def withBehavior (u : ℝ × ℝ × ℝ) (b : ℝ) : ℝ × ℝ × ℝ := (u.1, u.2.1, b)

private theorem continuous_withBehavior :
    Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => withBehavior p.1 p.2) := by
  unfold withBehavior
  fun_prop

private theorem withBehavior_dist_lt {u v : ℝ × ℝ × ℝ} {x y r : ℝ}
    (hu : dist u v < r) (hx : dist x y < r) :
    dist (withBehavior u x) (withBehavior v y) < r := by
  simp only [Prod.dist_eq, withBehavior, max_lt_iff] at hu ⊢
  exact ⟨hu.1, hu.2.1, hx⟩

private theorem uniform_near_time {E : Type*} [MetricSpace E]
    {u : ℕ → ℝ → E} {v : ℝ → E} {K : Set ℝ}
    (hu : TendstoUniformlyOn u v atTop K) {a : ℝ} (hv : ContinuousAt v a) {r : ℝ}
    (hr : 0 < r) :
    ∃ η > 0, ∀ᶠ k in atTop, ∀ t ∈ K, dist t a < η → dist (u k t) (v a) < r := by
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.mp hv (r / 2) (half_pos hr)
  refine ⟨η, hη, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (r / 2) (half_pos hr)] with k hk t ht hta
  have h₁ := hk t ht
  have h₂ := hη' hta
  have h₃ := dist_triangle (u k t) (v t) (v a)
  rw [dist_comm (u k t) (v t)] at h₃
  linarith

private theorem tendsto_eval_uniform {E : Type*} [MetricSpace E]
    {u : ℕ → ℝ → E} {v : ℝ → E} {K : Set ℝ}
    (hu : TendstoUniformlyOn u v atTop K) {t : ℕ → ℝ} {a : ℝ}
    (ht : ∀ᶠ k in atTop, t k ∈ K) (hta : Tendsto t atTop (𝓝 a)) (hv : ContinuousAt v a) :
    Tendsto (fun k => u k (t k)) atTop (𝓝 (v a)) := by
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  obtain ⟨η, hη, hun⟩ := uniform_near_time hu hv hr
  filter_upwards [hun, ht, Metric.tendsto_nhds.mp hta η hη] with k hk hk' ha
  exact hk _ hk' ha

private theorem recover_behavior {x : ℝ → ℝ} {a b α β z δ : ℝ} (hab : a ≤ b)
    (hx : ContinuousOn x (Icc a b)) (hz : z ∈ uIcc α β)
    (ha : dist (x a) α < δ) (hb : dist (x b) β < δ) :
    ∃ t ∈ Icc a b, dist (x t) z < δ := by
  by_cases h : z ∈ uIcc (x a) (x b)
  · obtain ⟨t, ht, htz⟩ := intermediate_value_uIcc (by simpa [uIcc_of_le hab] using hx) h
    have hδ : 0 < δ := dist_nonneg.trans_lt ha
    exact ⟨t, by rwa [uIcc_of_le hab] at ht, by simpa [htz] using hδ⟩
  · rw [uIcc, mem_Icc, not_and_or, not_le, not_le] at h
    have hza : min α β ≤ z := hz.1
    have hzb : z ≤ max α β := hz.2
    have ha' := abs_lt.mp (show |x a - α| < δ by simpa [Real.dist_eq] using ha)
    have hb' := abs_lt.mp (show |x b - β| < δ by simpa [Real.dist_eq] using hb)
    rcases h with h | h
    · rw [lt_min_iff] at h
      rcases min_le_iff.mp hza with h' | h'
      · exact ⟨a, left_mem_Icc.mpr hab, by
          rw [Real.dist_eq]
          exact abs_lt.mpr ⟨by linarith [h.1],
          by linarith [ha'.2]⟩⟩
      · exact ⟨b, right_mem_Icc.mpr hab, by
          rw [Real.dist_eq]
          exact abs_lt.mpr ⟨by linarith [h.2],
          by linarith [hb'.2]⟩⟩
    · rw [max_lt_iff] at h
      rcases le_max_iff.mp hzb with h' | h'
      · exact ⟨a, left_mem_Icc.mpr hab, by
          rw [Real.dist_eq]
          exact abs_lt.mpr ⟨by linarith [ha'.1],
          by linarith [h.1]⟩⟩
      · exact ⟨b, right_mem_Icc.mpr hab, by
          rw [Real.dist_eq]
          exact abs_lt.mpr ⟨by linarith [hb'.1],
          by linarith [h.2]⟩⟩

private theorem time_near_interval {a b t η : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hη : 0 < η) : ∃ r ∈ Ioo a b, dist r t < η := by
  have h : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  obtain ⟨r, hr, hr'⟩ := Metric.mem_closure_iff.mp h η hη
  exact ⟨r, hr, by rwa [dist_comm]⟩

private theorem time_classify {τ : ℕ → ℝ} {n : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (htn : t ≤ startTime τ n) :
    t = 0 ∨ (∃ j < n, t = startTime τ (j + 1)) ∨
      ∃ j < n, t ∈ Ioo (startTime τ j) (startTime τ (j + 1)) := by
  induction n with
  | zero =>
    left
    have hn : startTime τ 0 = 0 := by simp [startTime]
    linarith
  | succ n ih =>
    rcases eq_or_lt_of_le htn with he | hl
    · exact Or.inr (Or.inl ⟨n, Nat.lt_succ_self _, he⟩)
    by_cases hn : t ≤ startTime τ n
    · rcases ih hn with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨j, by omega, h⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, h⟩)
    · exact Or.inr (Or.inr ⟨n, Nat.lt_succ_self _, lt_of_not_ge hn, hl⟩)

private theorem vertical_segment {s i a b : ℝ} :
    segment ℝ (s, i, a) (s, i, b) = (fun z => (s, i, z)) '' uIcc a b := by
  rw [← Prod.image_mk_segment_right (𝕜 := ℝ) s (i, a) (i, b),
    ← Prod.image_mk_segment_right (𝕜 := ℝ) i a b, image_image, segment_eq_uIcc]

/-- The singular orbit with the final arc truncated at slow time (T). -/
private noncomputable def truncatedOrbit (P : Params) (s i b : ℝ) (n : ℕ)
    (S I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ) (T : ℝ) : Set (ℝ × ℝ × ℝ) :=
  segment ℝ (s, i, b) (s, i, sheet P i 0) ∪
    (⋃ j < n, (fun t => (S j t, I j t, sheet P i j)) '' Icc 0 (τ j)) ∪
    (⋃ j < n, segment ℝ (S j (τ j), I j (τ j), 0) (S j (τ j), I j (τ j), 1)) ∪
    (fun t => (S n t, I n t, 1)) '' Icc 0 (T - startTime τ n)

private theorem truncatedOrbit_subset (P : Params) (s i b : ℝ) (n : ℕ)
    (S I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ) (T : ℝ) :
    truncatedOrbit P s i b n S I τ T ⊆ singularOrbitSet P s i b n S I τ :=
  union_subset_union Subset.rfl (image_mono Icc_subset_Ici_self)

private theorem truncatedOrbit_compact {P : Params} {s i b : ℝ} {n : ℕ}
    {S I : ℕ → ℝ → ℝ} {τ : ℕ → ℝ} (hs : IsSingularOrbit P s i n S I τ) (T : ℝ) :
    IsCompact (truncatedOrbit P s i b n S I τ T) := by
  have hS j (hj : j ≤ n) : ContinuousOn (S j) (Ici 0) :=
    fun t ht =>
      ((hs.isSlowLimitSolution j hj).hasDerivAt_susceptible t ht).continuousAt.continuousWithinAt
  have hI j (hj : j ≤ n) : ContinuousOn (I j) (Ici 0) :=
    fun t ht =>
      ((hs.isSlowLimitSolution j hj).hasDerivAt_infected t ht).continuousAt.continuousWithinAt
  have ha j (hj : j ≤ n) (r w : ℝ) :
      IsCompact ((fun t => (S j t, I j t, w)) '' Icc 0 r) :=
    isCompact_Icc.image_of_continuousOn
      (((hS j hj).prodMk ((hI j hj).prodMk continuousOn_const)).mono Icc_subset_Ici_self)
  have hseg (s i a b : ℝ) : IsCompact (segment ℝ (s, i, a) (s, i, b)) := by
    rw [vertical_segment]
    exact isCompact_Icc.image (by fun_prop)
  have hc₀ := hseg s i b (sheet P i 0)
  have hc₁ : IsCompact (⋃ j < n, (fun t => (S j t, I j t, sheet P i j)) '' Icc 0 (τ j)) :=
    (finite_Iio n).isCompact_biUnion fun j hj => ha j hj.le _ _
  have hc₂ : IsCompact (⋃ j < n,
      segment ℝ (S j (τ j), I j (τ j), (0 : ℝ)) (S j (τ j), I j (τ j), 1)) :=
    (finite_Iio n).isCompact_biUnion fun j _ => hseg (S j (τ j)) (I j (τ j)) 0 1
  exact ((hc₀.union hc₁).union hc₂).union (ha n le_rfl _ _)

private theorem eventually_near_compact {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) {A : ℕ → Set E}
    (h : ∀ p ∈ K, ∀ r > 0, ∀ᶠ k in atTop, ∃ q ∈ A k, dist p q < r) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ k in atTop, ∀ p ∈ K, ∃ q ∈ A k, dist p q < r := by
  classical
  by_contra hn
  have hf : ∃ᶠ k in atTop, ∃ p ∈ K, ∀ q ∈ A k, ¬ dist p q < r := by
    refine (not_eventually.mp hn).mono fun k hk => ?_
    push Not at hk
    obtain ⟨p, hp, hfar⟩ := hk
    exact ⟨p, hp, fun q hq => not_lt.mpr (hfar q hq)⟩
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop hf
  choose p hp hfar using hψ'
  obtain ⟨p₀, hp₀, φ, hφ, hpφ⟩ := hK.isSeqCompact hp
  have hnear := (hψ.comp hφ).tendsto_atTop.eventually (h p₀ hp₀ (r / 2) (half_pos hr))
  have hlim := Metric.tendsto_nhds.mp hpφ (r / 2) (half_pos hr)
  obtain ⟨k, hk, q, hq, hqr⟩ := (hlim.and hnear).exists
  have hd := dist_triangle (p (φ k)) p₀ q
  change dist (p (φ k)) p₀ < r / 2 at hk
  exact hfar (φ k) q hq (by linarith)


private theorem no_initial_overshoot {P : Params} {e : ℕ → ℝ} (he : ∀ k, 0 < e k)
    (he₀ : Tendsto e atTop (𝓝 0)) {S I x : ℕ → ℝ → ℝ}
    (h : ∀ k, IsSolution P (e k)⁻¹ (S k) (I k) (x k))
    (hx : ∀ k t, 0 ≤ t → x k t ∈ Ioo 0 1) {s i b w H : ℝ} (hH : 0 < H)
    (hw : w = 0 ∨ w = 1) (hgap : OnSide w (payoffGap P i)) (hb : ∀ k, x k 0 = b)
    {v : ℝ → ℝ × ℝ × ℝ} (hvc : Continuous v) (hv₀ : v 0 = (s, i, 0))
    (hv : TendstoUniformlyOn (fun k => lifted (e k) (S k) (I k) (x k)) v atTop (Icc 0 H)) :
    ∃ a > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 a, x k t ∈ uIcc b w := by
  let F (p : ℝ × (ℝ × ℝ × ℝ)) :=
    (2 * w - 1) * (payoffGap P p.2.2.1 + p.1 * ((P.βa - P.βn) * p.2.2.1))
  have hFc : Continuous F := by unfold F payoffGap; fun_prop
  have hp : 0 < F (0, v 0) := by simpa [F, hv₀, OnSide] using hgap
  have hopen := (hFc.tendsto (0, v 0)).eventually (eventually_gt_nhds hp)
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hopen
  obtain ⟨η, hη, hun⟩ := uniform_near_time hv hvc.continuousAt hr
  let a := min H (η / 2)
  have ha : 0 < a := lt_min hH (half_pos hη)
  refine ⟨a, ha, ?_⟩
  filter_upwards [hun, Metric.tendsto_nhds.mp he₀ r hr] with k hk hke
  have hpos t (ht : t ∈ Icc 0 a) : 0 < F (e k, lifted (e k) (S k) (I k) (x k) t) := by
    apply hnear
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hke, hk t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2.trans (min_le_right H (η / 2))])⟩
  have hder t (ht : t ∈ Icc 0 a) : HasDerivAt (fun u => (2 * w - 1) * x k u)
      (x k t * (1 - x k t) * (F (e k, lifted (e k) (S k) (I k) (x k) t) / e k)) t := by
    refine (((h k).hasDerivAt_behavior t ht.1).const_mul (2 * w - 1)).congr_deriv ?_
    dsimp [F, lifted, behaviorRate]
    field_simp [(he k).ne']
    ring
  have hm : MonotoneOn (fun u => (2 * w - 1) * x k u) (Icc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hti := interior_subset ht
    have hxt := hx k t hti.1
    rw [(hder t hti).deriv]
    exact mul_nonneg (mul_nonneg hxt.1.le (sub_nonneg.mpr hxt.2.le))
      (div_nonneg (hpos t hti).le (he k).le)
  intro t ht
  have hxt := hx k t ht.1
  have h₀ := hx k 0 le_rfl
  have hh := hm ⟨le_rfl, ha.le⟩ ht ht.1
  dsimp at hh
  rw [hb] at hh h₀
  rcases hw with rfl | rfl
  · rw [uIcc_of_ge h₀.1.le]
    exact ⟨hxt.1.le, by linarith⟩
  · rw [uIcc_of_le h₀.2.le]
    exact ⟨by linarith, hxt.2.le⟩

private theorem eventual_vertical {U : ℕ → ℝ → ℝ × ℝ × ℝ} {v : ℝ → ℝ × ℝ × ℝ}
    {x : ℕ → ℝ → ℝ} {T : ℝ}
    (hU : TendstoUniformlyOn U v atTop (Icc 0 T))
    (hx : ∀ k, ContinuousOn (x k) (Icc 0 T))
    {t a b z : ℝ} (hc : ContinuousAt v t) (hz : z ∈ uIcc a b)
    (hbracket : ∀ η > 0, ∃ l r, l ∈ Icc 0 T ∧ r ∈ Icc 0 T ∧ l ≤ r ∧
      dist l t < η ∧ dist r t < η ∧
      Tendsto (fun k => x k l) atTop (𝓝 a) ∧ Tendsto (fun k => x k r) atTop (𝓝 b))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∃ u ∈ Icc 0 T,
      dist (withBehavior (U k u) (x k u)) (withBehavior (v t) z) < δ := by
  obtain ⟨η, hη, hun⟩ := uniform_near_time hU hc hδ
  obtain ⟨l, r, hl, hr, hlr, hlt, hrt, ha, hb⟩ := hbracket η hη
  filter_upwards [hun, Metric.tendsto_nhds.mp ha δ hδ, Metric.tendsto_nhds.mp hb δ hδ]
    with k hk hka hkb
  have hsub : Icc l r ⊆ Icc 0 T := fun u hu => ⟨hl.1.trans hu.1, hu.2.trans hr.2⟩
  obtain ⟨u, hu, hu'⟩ := recover_behavior hlr ((hx k).mono hsub) hz hka hkb
  have ht' : dist u t < η := by
    rw [Real.dist_eq, abs_lt] at hlt hrt ⊢
    exact ⟨hlt.1.trans_le (sub_le_sub_right hu.1 _), (sub_le_sub_right hu.2 _).trans_lt hrt.2⟩
  exact ⟨u, hsub hu, withBehavior_dist_lt (hk u (hsub hu) ht') hu'⟩

private theorem finite_orbit_approx {P : Params} (hP : P.Admissible)
    {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (he₀ : Tendsto e atTop (𝓝 0))
    {S' I' x : ℕ → ℝ → ℝ} (h : ∀ k, IsSolution P (e k)⁻¹ (S' k) (I' k) (x k))
    {s i b : ℝ} (h₀ : ∀ k, InTriangle (S' k 0) (I' k 0))
    (hx₀ : ∀ k, x k 0 = b) (hb : b ∈ Ioo 0 1) (hi : i ≠ threshold P)
    {n : ℕ} {S I : ℕ → ℝ → ℝ} {τ : ℕ → ℝ} (hs : IsSingularOrbit P s i n S I τ)
    (hdeg : ∀ j < n, I j (τ j) ≠ threshold P) {T H : ℝ}
    (hT : startTime τ n < T) (hTH : T < H)
    {v : ℝ → ℝ × ℝ × ℝ} (hv : LimitEquations P H v) (hv₀ : v 0 = (s, i, 0))
    (hu : TendstoUniformlyOn (fun k => lifted (e k) (S' k) (I' k) (x k)) v atTop (Icc 0 H))
    {δ : ℝ} (hδ : 0 < δ) :
    let A k := (fun t => (S' k t, I' k t, x k t)) '' Icc 0 T
    let K := truncatedOrbit P s i b n S I τ T
    ∀ᶠ k in atTop, (∀ p ∈ A k, ∃ q ∈ K, dist p q < δ) ∧
      (∀ q ∈ K, ∃ p ∈ A k, dist q p < δ) := by
  classical
  let U k := lifted (e k) (S' k) (I' k) (x k)
  let A k := (fun t => (S' k t, I' k t, x k t)) '' Icc 0 T
  let K := truncatedOrbit P s i b n S I τ T
  let a := startTime τ
  let w := sheet P i
  have ha0 : a 0 = 0 := by simp [a, startTime]
  have hτ j (hj : j < n) := (hs.isExitTime j hj).1
  have hstep j (hj : j < n) : a j < a (j + 1) :=
    startTime_lt hτ (Nat.lt_succ_self _) (by omega)
  have hle {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) : a j ≤ a k :=
    (eq_or_lt_of_le hjk).elim (fun h => by rw [h]) fun h => (startTime_lt hτ h hk).le
  have hpos j (hj : j ≤ n) : 0 ≤ a j := by simpa only [ha0] using hle (Nat.zero_le j) hj
  have hT₀ := (hpos n le_rfl).trans_lt hT
  let E j := if j < n then a (j + 1) else T
  have hE j (hj : j ≤ n) : a j < E j ∧ E j ≤ T := by
    by_cases hn : j < n
    · have hh : a (j + 1) ≤ a n := hle (by omega) le_rfl
      exact ⟨by simpa [E, hn] using hstep j hn, by simpa [E, hn] using hh.trans hT.le⟩
    · obtain rfl : j = n := by omega
      simpa [E] using hT
  obtain ⟨hEq, hLast, hSign⟩ := identify_limit hP hi hs hdeg (hT.trans hTH) hv hv₀
  have hval j (hj : j ≤ n) {t : ℝ} (ht : t ∈ Icc (a j) (E j)) :
      v t = arc P (S j) (I j) (a j) t := by
    by_cases hl : j < n
    · exact hEq j hl (by simpa [E, hl] using ht)
    · have hjn : j = n := by omega
      subst j
      exact hLast ⟨ht.1, ht.2.trans ((hE n le_rfl).2.trans hTH.le)⟩
  have hlastEq {t : ℝ} (ht : t ∈ Icc (a n) T) :
      v t = arc P (S n) (I n) (a n) t := hLast ⟨ht.1, ht.2.trans hTH.le⟩
  have hx k t (ht : 0 ≤ t) : x k t ∈ Ioo 0 1 :=
    (solution_bounds hP (h k) (h₀ k) (by rw [hx₀]; exact hb) ht).2
  have hxc k : ContinuousOn (x k) (Icc 0 T) :=
    fun t ht => ((h k).hasDerivAt_behavior t ht.1).continuousAt.continuousWithinAt
  have huT : TendstoUniformlyOn U v atTop (Icc 0 T) :=
    hu.mono fun t ht => ⟨ht.1, ht.2.trans hTH.le⟩
  have hside j (hj : j ≤ n) {t : ℝ} (ht : t ∈ Ioo (a j) (E j)) : OnSide (w j) (v t).2.2 := by
    apply hSign j hj t
    refine ⟨ht.1, ?_⟩
    by_cases hl : j < n
    · simpa [E, hl] using ht.2
    · have ht' : t < T := by simpa [E, hl] using ht.2
      simpa [hl] using ht'.trans hTH
  have hbehavior {t : ℝ} {z : ℝ} (ht : t ∈ Icc 0 T) (hw : z = 0 ∨ z = 1)
      (hz : OnSide z (v t).2.2) : Tendsto (fun k => x k t) atTop (𝓝 z) :=
    tendsto_of_scaledLogit he he₀ (fun k => hx k t ht.1) hw
      (((continuous_snd.comp continuous_snd).tendsto (v t)).comp (huT.tendsto_at ht)) hz
  have hbeh j (hj : j ≤ n) {t : ℝ} (ht : t ∈ Ioo (a j) (E j)) :
      Tendsto (fun k => x k t) atTop (𝓝 (w j)) :=
    hbehavior ⟨(hpos j hj).trans ht.1.le, ht.2.le.trans (hE j hj).2⟩
      (sheet_eq_zero_or_one _ _ _) (hside j hj ht)
  obtain ⟨d, hd, hover⟩ := no_initial_overshoot he he₀ h hx (hT₀.trans hTH)
    (sheet_eq_zero_or_one P i 0) (initial_side hP hi) hx₀ hv.continuous hv₀ hu
  have hup : ∀ᶠ k in atTop, ∀ p ∈ A k, ∃ q ∈ K, dist p q < δ := by
    by_contra hn
    have hf : ∃ᶠ k in atTop, ∃ t ∈ Icc 0 T,
        ∀ q ∈ K, ¬ dist (withBehavior (U k t) (x k t)) q < δ := by
      refine (not_eventually.mp hn).mono fun k hk => ?_
      push Not at hk
      obtain ⟨_, ⟨t, ht, rfl⟩, hfar⟩ := hk
      exact ⟨t, ht, fun q hq => not_lt.mpr (hfar q hq)⟩
    obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop hf
    choose t ht hfar using hψ'
    have hmem k : (t k, x (ψ k) (t k)) ∈ Icc 0 T ×ˢ Icc 0 1 :=
      ⟨ht k, Ioo_subset_Icc_self (hx _ _ (ht k).1)⟩
    obtain ⟨⟨t₀, z⟩, ⟨ht₀, hz⟩, φ, hφ, hlim⟩ :=
      (isCompact_Icc.prod isCompact_Icc).isSeqCompact hmem
    have hp := (hψ.comp hφ).tendsto_atTop
    have htl : Tendsto (fun k => t (φ k)) atTop (𝓝 t₀) :=
      (continuous_fst.tendsto _).comp hlim
    have hxl : Tendsto (fun k => x (ψ (φ k)) (t (φ k))) atTop (𝓝 z) :=
      (continuous_snd.tendsto _).comp hlim
    have hUφ : TendstoUniformlyOn (fun k => U (ψ (φ k))) v atTop (Icc 0 T) :=
      fun s hs => hp.eventually (huT s hs)
    have hUl := tendsto_eval_uniform hUφ
      (Eventually.of_forall fun k => ht (φ k)) htl hv.continuous.continuousAt
    have hpl : Tendsto (fun k => withBehavior (U (ψ (φ k)) (t (φ k))) (x (ψ (φ k)) (t (φ k))))
        atTop (𝓝 (withBehavior (v t₀) z)) :=
      (continuous_withBehavior.tendsto _).comp (hUl.prodMk_nhds hxl)
    have hforce {b' : ℝ} (hw : b' = 0 ∨ b' = 1) (hz' : OnSide b' (v t₀).2.2) : z = b' :=
      tendsto_nhds_unique hxl (tendsto_of_scaledLogit (fun k => he _) (he₀.comp hp)
        (fun k => hx _ _ (ht (φ k)).1) hw
        (((continuous_snd.comp continuous_snd).tendsto (v t₀)).comp hUl) hz')
    have hK : withBehavior (v t₀) z ∈ K := by
      by_cases htn : t₀ ≤ a n
      · rcases time_classify ht₀.1 htn with rfl | ⟨j, hj, htime⟩ | ⟨j, hj, htime⟩
        · have hxt : ∀ᶠ k in atTop, x (ψ (φ k)) (t (φ k)) ∈ uIcc b (w 0) := by
            filter_upwards [hp.eventually hover, htl.eventually (eventually_lt_nhds hd)]
              with k hk hk'
            exact hk _ ⟨(ht (φ k)).1, hk'.le⟩
          have hzb := isClosed_Icc.mem_of_tendsto hxl hxt
          apply Or.inl ∘ Or.inl ∘ Or.inl
          rw [hv₀, vertical_segment]
          exact ⟨z, hzb, rfl⟩
        · have heq := hEq j hj ⟨(hstep j hj).le, le_rfl⟩
          have harg : a (j + 1) - a j = τ j := by
            dsimp [a]; rw [startTime_succ]; ring
          apply Or.inl ∘ Or.inr
          refine mem_iUnion₂.mpr ⟨j, hj, ?_⟩
          change t₀ = a (j + 1) at htime
          rw [htime, heq, vertical_segment, uIcc_of_le zero_le_one]
          refine ⟨z, hz, ?_⟩
          change (S j (τ j), I j (τ j), z) =
            (S j (a (j + 1) - a j), I j (a (j + 1) - a j), z)
          rw [harg]
        · have htz := hforce (sheet_eq_zero_or_one P i j)
            (hSign j hj.le t₀ ⟨htime.1, by simpa [hj] using htime.2⟩)
          have heq := hEq j hj (Ioo_subset_Icc_self htime)
          apply Or.inl ∘ Or.inl ∘ Or.inr
          refine mem_iUnion₂.mpr ⟨j, hj, t₀ - a j, ⟨sub_nonneg.mpr htime.1.le, ?_⟩, ?_⟩
          · have h' := htime.2.le
            dsimp [a] at h' ⊢
            rw [startTime_succ] at h'
            linarith
          · rw [htz, heq]
            rfl
      · have ht' := lt_of_not_ge htn
        have htz := hforce (Or.inr rfl) (by
          simpa [hs.sheet_last] using hSign n le_rfl t₀ ⟨ht', by simpa using ht₀.2.trans_lt hTH⟩)
        apply Or.inr
        refine ⟨t₀ - a n, ⟨sub_nonneg.mpr ht'.le, sub_le_sub_right ht₀.2 _⟩, ?_⟩
        rw [htz, hlastEq ⟨ht'.le, ht₀.2⟩]
        rfl
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hpl δ hδ).exists
    exact hfar (φ k) _ hK hk
  have hdown : ∀ q ∈ K, ∀ r > 0, ∀ᶠ k in atTop, ∃ p ∈ A k, dist q p < r := by
    have hVertical {t α β z : ℝ} (hz : z ∈ uIcc α β)
        (hbr : ∀ η > 0, ∃ l r, l ∈ Icc 0 T ∧ r ∈ Icc 0 T ∧ l ≤ r ∧
          dist l t < η ∧ dist r t < η ∧ Tendsto (fun k => x k l) atTop (𝓝 α) ∧
          Tendsto (fun k => x k r) atTop (𝓝 β)) (r : ℝ) (hr : 0 < r) :
        ∀ᶠ k in atTop, ∃ p ∈ A k, dist (withBehavior (v t) z) p < r := by
      filter_upwards [eventual_vertical huT hxc hv.continuous.continuousAt hz hbr hr]
        with k hk
      obtain ⟨u, hu', hd'⟩ := hk
      exact ⟨_, ⟨u, hu', rfl⟩, by rwa [dist_comm]⟩
    have hArc j (hj : j ≤ n) {t : ℝ} (ht : t ∈ Icc (a j) (E j)) (r : ℝ) (hr : 0 < r) :
        ∀ᶠ k in atTop, ∃ p ∈ A k, dist (withBehavior (v t) (w j)) p < r := by
      obtain ⟨η, hη, hnear⟩ := uniform_near_time huT hv.continuous.continuousAt hr
      obtain ⟨u, hu', hut⟩ := time_near_interval (hE j hj).1 ht hη
      have huT' : u ∈ Icc 0 T := ⟨(hpos j hj).trans hu'.1.le, hu'.2.le.trans (hE j hj).2⟩
      filter_upwards [hnear, Metric.tendsto_nhds.mp (hbeh j hj hu') r hr] with k hk hxk
      exact ⟨_, ⟨u, huT', rfl⟩, by rw [dist_comm]; exact withBehavior_dist_lt (hk u huT' hut) hxk⟩
    intro q hq r hr
    rcases hq with ((hq | hq) | hq) | hq
    · rw [vertical_segment] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      have heq : ((s, i, z) : ℝ × ℝ × ℝ) = withBehavior (v 0) z := by rw [hv₀]; rfl
      change ∀ᶠ k in atTop, ∃ p ∈ A k, dist (s, i, z) p < r
      rw [heq]
      apply hVertical hz _ r hr
      intro η hη
      obtain ⟨u, hui, huη⟩ := time_near_interval (hE 0 (Nat.zero_le n)).1
        (left_mem_Icc.mpr (hE 0 (Nat.zero_le n)).1.le) hη
      rw [ha0] at huη
      have h0u : 0 ≤ u := by simpa [ha0] using hui.1.le
      refine ⟨0, u, ⟨le_rfl, hT₀.le⟩, ⟨h0u, hui.2.le.trans (hE 0 (Nat.zero_le n)).2⟩,
        h0u, by simpa using hη, huη, ?_, hbeh 0 (Nat.zero_le n) hui⟩
      simpa only [hx₀] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b))
    · obtain ⟨j, hj, u, hu', rfl⟩ := mem_iUnion₂.mp hq
      have hau : a j + u ∈ Icc (a j) (E j) := by
        refine ⟨le_add_of_nonneg_right hu'.1, ?_⟩
        simpa [E, hj, a, startTime_succ] using add_le_add_left hu'.2 (a j)
      have heq : (S j u, I j u, w j) = withBehavior (v (a j + u)) (w j) := by
        rw [hval j hj.le hau]
        simp [withBehavior, arc]
      change ∀ᶠ k in atTop, ∃ p ∈ A k, dist (S j u, I j u, w j) p < r
      rw [heq]
      exact hArc j hj.le hau r hr
    · obtain ⟨j, hj, hq'⟩ := mem_iUnion₂.mp hq
      rw [vertical_segment, uIcc_of_le zero_le_one] at hq'
      obtain ⟨z, hz, rfl⟩ := hq'
      have ha' : a (j + 1) - a j = τ j := by simp [a, startTime_succ]
      have heq : (S j (τ j), I j (τ j), z) = withBehavior (v (a (j + 1))) z := by
        rw [hEq j hj ⟨(hstep j hj).le, le_rfl⟩]
        change (S j (τ j), I j (τ j), z) = (S j (a (j + 1) - a j), I j (a (j + 1) - a j), z)
        rw [ha']
      have hz' : z ∈ uIcc (w j) (w (j + 1)) := by
        change z ∈ uIcc (sheet P i j) (sheet P i (j + 1))
        rw [sheet_succ]
        rcases sheet_eq_zero_or_one P i j with hw | hw <;> norm_num [hw] <;> exact hz
      change ∀ᶠ k in atTop, ∃ p ∈ A k, dist (S j (τ j), I j (τ j), z) p < r
      rw [heq]
      apply hVertical hz' _ r hr
      intro η hη
      have hlj : a (j + 1) ∈ Icc (a j) (E j) := by
        exact ⟨(hstep j hj).le, by simp [E, hj]⟩
      have hj₁ : j + 1 ≤ n := by omega
      obtain ⟨l, hl, hlη⟩ := time_near_interval (hE j hj.le).1 hlj hη
      obtain ⟨u, hu', huη⟩ := time_near_interval (hE (j + 1) hj₁).1
        (left_mem_Icc.mpr (hE (j + 1) hj₁).1.le) hη
      have hl' : l < a (j + 1) := by simpa [E, hj] using hl.2
      exact ⟨l, u, ⟨(hpos j hj.le).trans hl.1.le, hl.2.le.trans (hE j hj.le).2⟩,
        ⟨(hpos (j + 1) hj₁).trans hu'.1.le, hu'.2.le.trans (hE (j + 1) hj₁).2⟩,
        (hl'.trans hu'.1).le, hlη, huη, hbeh j hj.le hl, hbeh (j + 1) hj₁ hu'⟩
    · obtain ⟨u, hu', rfl⟩ := hq
      have hau : a n + u ∈ Icc (a n) (E n) := by
        refine ⟨le_add_of_nonneg_right hu'.1, ?_⟩
        simp only [E, lt_irrefl, ite_false]
        linarith [hu'.2]
      have heq : (S n u, I n u, (1 : ℝ)) = withBehavior (v (a n + u)) (w n) := by
        rw [hval n le_rfl hau]
        simp [withBehavior, arc, w, hs.sheet_last]
      change ∀ᶠ k in atTop, ∃ p ∈ A k, dist (S n u, I n u, 1) p < r
      rw [heq]
      exact hArc n le_rfl hau r hr
  exact hup.and (eventually_near_compact (truncatedOrbit_compact hs T) hdown hδ)


/-! ### Passage to the full orbit -/

private theorem eventually_small_of_subseq {p : ℝ → Prop}
    (h : ∀ e : ℕ → ℝ, (∀ k, e k ∈ Ioc 0 1) → Tendsto e atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, ∀ᶠ k in atTop, p (e (φ k))) :
    ∀ᶠ ε in 𝓝[>] 0, p ε := by
  by_contra hn
  have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε'
    exact ⟨hε, hε'.le⟩
  obtain ⟨e, he, hbad⟩ := exists_seq_forall_of_frequently ((not_eventually.mp hn).and_eventually hI)
  obtain ⟨φ, hφ⟩ := h e (fun k => (hbad k).2) (he.mono_right nhdsWithin_le_nhds)
  obtain ⟨k, hk⟩ := hφ.exists
  exact (hbad (φ k)).1 hk

private theorem slow_orbits_near {P : Params} (hP : P.Admissible) {s i b : ℝ}
    (h₀ : InTriangle s i) (hb : b ∈ Ioo 0 1) (hi : i ≠ threshold P)
    {n : ℕ} {S I : ℕ → ℝ → ℝ} {τ : ℕ → ℝ}
    (hs : IsSingularOrbit P s i n S I τ) (hdeg : ∀ j < n, I j (τ j) ≠ threshold P)
    {Sf : ℝ} (hSf : Tendsto (S n) atTop (𝓝 Sf))
    {Sε Iε xε : ℝ → ℝ → ℝ}
    (h : ∀ ε, 0 < ε → IsSolution P ε⁻¹ (Sε ε) (Iε ε) (xε ε) ∧
      Sε ε 0 = s ∧ Iε ε 0 = i ∧ xε ε 0 = b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] 0,
      Metric.hausdorffEDist ((fun t => (Sε ε t, Iε ε t, xε ε t)) '' Ici 0)
          (singularOrbitSet P s i b n S I τ) ≤ ENNReal.ofReal (3 * δ) ∧
      ∃ L, Tendsto (fun t => (Sε ε t, Iε ε t, xε ε t)) atTop (𝓝 (L, 0, 1)) ∧
        dist L Sf ≤ 3 * δ := by
  have hβ := hP.γ_pos.trans hP.γ_lt_βn
  have hlast : IsSlowLimitSolution P (S n) (I n) (fun _ => 1) := by
    simpa only [hs.sheet_last] using hs.isSlowLimitSolution n le_rfl
  obtain ⟨hIn, hSub⟩ := normal_limit hP hlast (arc_initial_triangle hP hs h₀ le_rfl) hSf
  let d := (P.γ - P.βn * Sf) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let C := max 1 (P.βn / d)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let m := min (infectedCutoff P) (δ / C)
  have hm : 0 < m := lt_min (infectedCutoff_pos hP) (div_pos hδ hC)
  let center : ℝ × ℝ × ℝ := (Sf, 0, 1)
  have hRn : Tendsto (fun t => (S n t, I n t, (1 : ℝ))) atTop (𝓝 center) :=
    hSf.prodMk_nhds (hIn.prodMk_nhds tendsto_const_nhds)
  have hB : P.βn * Sf < P.γ - d := by dsimp [d]; linarith
  obtain ⟨r, hr⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hRn δ hδ).and (((hSf.const_mul P.βn).eventually_lt_const hB).and
      (hIn.eventually_lt_const hm)))
  let A := max 1 r
  let T := startTime τ n + A
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hT : startTime τ n < T := lt_add_of_pos_right _ hA
  have hT₀ : 0 ≤ T := by
    have hnon : 0 ≤ startTime τ n := by
      unfold startTime
      refine Finset.sum_nonneg fun j hj => (hs.isExitTime j (Finset.mem_range.mp hj)).1.le
    exact hnon.trans hT.le
  let Q : ℝ × ℝ × ℝ := (S n A, I n A, 1)
  have hQ : Q ∈ singularOrbitSet P s i b n S I τ := Or.inr ⟨A, hA.le, rfl⟩
  have hq := hr A (le_max_right _ _)
  apply eventually_small_of_subseq
  intro e he he₀
  let H := T + 1
  have hTH : T < H := by dsimp [H]; linarith
  let hE k := h (e k) (he k).1
  obtain ⟨v, φ, hφ, hv₀, hv, hu⟩ := subsequence_limitEquations hP he he₀
    (fun k => (hE k).1) h₀ hb (fun k => (hE k).2.1) (fun k => (hE k).2.2.1)
    (fun k => (hE k).2.2.2) (hT₀.trans hTH.le)
  let f k := e (φ k)
  let F k t := (Sε (f k) t, Iε (f k) t, xε (f k) t)
  have hh₀ k : InTriangle (Sε (f k) 0) (Iε (f k) 0) := by
    rw [(hE (φ k)).2.1, (hE (φ k)).2.2.1]
    exact h₀
  have hxb k : xε (f k) 0 ∈ Ioo 0 1 := by rw [(hE (φ k)).2.2.2]; exact hb
  have htraj := finite_orbit_approx hP (fun k => (he (φ k)).1)
    (he₀.comp hφ.tendsto_atTop) (fun k => (hE (φ k)).1) hh₀
    (fun k => (hE (φ k)).2.2.2) hb hi hs hdeg hT hTH hv hv₀ hu hδ
  obtain ⟨_, heq, hsign⟩ := identify_limit hP hi hs hdeg (hT.trans hTH) hv hv₀
  have huT := hu.tendsto_at (show T ∈ Icc 0 H from ⟨hT₀, hTH.le⟩)
  have hTz : OnSide 1 (v T).2.2 := by
    simpa [hs.sheet_last] using hsign n le_rfl T ⟨hT, by simpa using hTH⟩
  have hxT : Tendsto (fun k => xε (f k) T) atTop (𝓝 1) :=
    tendsto_of_scaledLogit (fun k => (he (φ k)).1) (he₀.comp hφ.tendsto_atTop)
      (fun k => (solution_bounds hP (hE (φ k)).1 (hh₀ k) (hxb k) hT₀).2) (Or.inr rfl)
      (((continuous_snd.comp continuous_snd).tendsto (v T)).comp huT) hTz
  have hFT : Tendsto (fun k => F k T) atTop (𝓝 Q) := by
    have hh := (continuous_withBehavior.tendsto (v T, 1)).comp (huT.prodMk_nhds hxT)
    have hq' : withBehavior (v T) 1 = Q := by
      rw [heq ⟨hT.le, hTH.le⟩]
      simp [Q, withBehavior, arc, T]
    change Tendsto (fun k => F k T) atTop (𝓝 Q)
    rw [← hq']
    exact hh
  have hSb : ∀ᶠ k in atTop, P.βn * Sε (f k) T < P.γ - d :=
    (((continuous_fst.tendsto Q).comp hFT).const_mul P.βn).eventually_lt_const hq.2.1
  have hIb : ∀ᶠ k in atTop, Iε (f k) T < m :=
    ((continuous_fst.comp continuous_snd).tendsto Q |>.comp hFT).eventually_lt_const hq.2.2
  refine ⟨φ, ?_⟩
  filter_upwards [htraj, Metric.tendsto_nhds.mp hFT δ hδ, hSb, hIb] with k hk hdist hsk hik
  have hpos t (ht : 0 ≤ t) := solution_bounds hP (hE (φ k)).1 (hh₀ k) (hxb k) ht
  obtain ⟨hTail, L, hL, -, -⟩ := tail_estimate hP (he (φ k)) (hE (φ k)).1 (hh₀ k) (hxb k)
    hT₀ hd hsk.le (hik.le.trans (min_le_left _ _))
  have hIbound : Iε (f k) T < δ / C := hik.trans_le (min_le_right _ _)
  have hImul : C * Iε (f k) T < δ := by
    simpa [mul_comm C] using (lt_div_iff₀ hC).mp hIbound
  have hIt : 0 ≤ Iε (f k) T := (hpos T hT₀).1.2.1.le
  have hIδ : Iε (f k) T < δ := (le_mul_of_one_le_left hIt (le_max_left _ _)).trans_lt hImul
  have hXδ : 1 - xε (f k) T < δ := by
    have hh := (max_lt_iff.mp (max_lt_iff.mp hdist).2).2
    change dist (xε (f k) T) 1 < δ at hh
    rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr (hpos T hT₀).2.2), neg_sub] at hh
  have hclose t (ht : T ≤ t) : dist (F k t) (F k T) < δ := by
    obtain ⟨hS₁, hS₂, hI₁, hX₁⟩ := hTail t ht
    have hSt := hS₂.trans_lt ((mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (P.βn / d))
      hIt).trans_lt hImul)
    have hu' := hpos t (hT₀.trans ht)
    simp only [F, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
      abs_lt.mpr ⟨by linarith [hu'.1.2.1], by linarith⟩,
      abs_lt.mpr ⟨by linarith, by linarith [hu'.2.2]⟩⟩
  have hTri t (ht : T ≤ t) : dist (F k t) center < 3 * δ := by
    have hD := dist_triangle (F k t) (F k T) center
    have hD' := dist_triangle (F k T) Q center
    linarith [hclose t ht, hq.1]
  have hLclose : dist (L, (0 : ℝ), (1 : ℝ)) center ≤ 3 * δ :=
    le_of_tendsto (hL.dist tendsto_const_nhds)
      ((eventually_ge_atTop T).mono fun t ht => (hTri t ht).le)
  refine ⟨Metric.hausdorffEDist_le_of_mem_edist ?_ ?_,
    ⟨L, hL, by simpa [center, Prod.dist_eq] using hLclose⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    by_cases hcut : t ≤ T
    · obtain ⟨q, hq', hq''⟩ := hk.1 (F k t) ⟨t, ⟨ht, hcut⟩, rfl⟩
      refine ⟨q, truncatedOrbit_subset P s i b n S I τ T hq', ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · refine ⟨Q, hQ, ?_⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      change dist (F k t) Q ≤ _
      linarith [dist_triangle (F k t) (F k T) Q, hclose t (le_of_not_ge hcut)]
  · intro q hq'
    by_cases hcut : q ∈ truncatedOrbit P s i b n S I τ T
    · obtain ⟨p, ⟨t, ht, rfl⟩, hp⟩ := hk.2 q hcut
      refine ⟨F k t, ⟨t, ht.1, rfl⟩, ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hlast' : q ∈ (fun t => (S n t, I n t, (1 : ℝ))) '' Ici 0 := by
        rcases hq' with h | h
        · exact (hcut (Or.inl h)).elim
        · exact h
      obtain ⟨u, hu', rfl⟩ := hlast'
      have hau : A ≤ u := by
        by_contra! hbad
        exact hcut (Or.inr ⟨u, ⟨hu', by simpa [T] using hbad.le⟩, rfl⟩)
      have hdist' := (hr u ((le_max_right _ _).trans hau)).1
      refine ⟨F k T, ⟨T, hT₀, rfl⟩, ?_⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have hD := dist_triangle (S n u, I n u, (1 : ℝ)) center Q
      have hD' := dist_triangle (S n u, I n u, (1 : ℝ)) Q (F k T)
      rw [dist_comm center Q] at hD
      rw [dist_comm Q (F k T)] at hD'
      linarith [hq.1]

private theorem slowTime_image {ε : ℝ} (he : 0 < ε) (f : ℝ → ℝ × ℝ × ℝ) :
    (fun t => f (t / ε)) '' Ici 0 = f '' Ici 0 := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t / ε, div_nonneg ht he.le, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * ε, mul_nonneg ht he.le, ?_⟩
    change f (t * ε / ε) = f t
    rw [mul_div_cancel_right₀ _ he.ne']

/-- **Theorem 1: orbits converge to the singular orbit** (Schecter 2021). Let the parameters be
admissible and let `(S₀, I₀, x₀)` have `S₀ > 0`, `I₀ > 0`, `S₀ + I₀ ≤ 1`, `I₀ ≠ I_c` and
`0 < x₀ < 1`. Let `(S j, I j)`, `j ≤ n`, with exit times `τ j` form a singular orbit from
`(S₀, I₀)` (`IsSingularOrbit`) that never exits a sheet at the threshold (`I j (τ j) ≠ I_c` for
`j < n`), and let `S n (t) → S_f`. Then:

1. for every `ε > 0` the fast system (13)–(15) has a solution from `(S₀, I₀, x₀)` on `τ ≥ 0`;
2. for any choice of such solutions `(Sε ε, Iε ε, xε ε)`, the Hausdorff extended distance
   between the orbit `{(Sε ε τ, Iε ε τ, xε ε τ) : τ ≥ 0}` and the singular orbit
   `singularOrbitSet P S₀ I₀ x₀ n S I τ` tends to `0` as `ε → 0⁺`;
3. for all small `ε > 0` the solution converges, as `τ → ∞`, to an equilibrium `(S_f^ε, 0, 1)`,
   and `S_f^ε → S_f` as `ε → 0⁺`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Theorem 1 (Sect. 4.6), proof in
Sect. 6.5. -/
public theorem tendsto_singularOrbitSet {P : Params} (hP : P.Admissible) {S₀ I₀ x₀ : ℝ}
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hSI : S₀ + I₀ ≤ 1) (hIc : I₀ ≠ threshold P) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) {n : ℕ} {S I : ℕ → ℝ → ℝ} {τ : ℕ → ℝ}
    (hsing : IsSingularOrbit P S₀ I₀ n S I τ) (hdeg : ∀ j < n, I j (τ j) ≠ threshold P)
    {Sf : ℝ} (hSf : Tendsto (S n) atTop (𝓝 Sf)) :
    (∀ ε, 0 < ε → ∃ S' I' x' : ℝ → ℝ, IsFastSolution P ε S' I' x' ∧
      S' 0 = S₀ ∧ I' 0 = I₀ ∧ x' 0 = x₀) ∧
    ∀ Sε Iε xε : ℝ → ℝ → ℝ, (∀ ε, 0 < ε → IsFastSolution P ε (Sε ε) (Iε ε) (xε ε) ∧
        Sε ε 0 = S₀ ∧ Iε ε 0 = I₀ ∧ xε ε 0 = x₀) →
      Tendsto (fun ε => Metric.hausdorffEDist ((fun t => (Sε ε t, Iε ε t, xε ε t)) '' Ici 0)
        (singularOrbitSet P S₀ I₀ x₀ n S I τ)) (𝓝[>] 0) (𝓝 0) ∧
      ∃ Sfε : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0,
          Tendsto (fun t => (Sε ε t, Iε ε t, xε ε t)) atTop (𝓝 (Sfε ε, 0, 1))) ∧
        Tendsto Sfε (𝓝[>] 0) (𝓝 Sf)
    := by
  classical
  have htriangle : InTriangle S₀ I₀ := ⟨hS₀, hI₀, hSI⟩
  have hx : x₀ ∈ Ioo 0 1 := ⟨hx₀, hx₁⟩
  constructor
  · intro ε hε
    obtain ⟨S', I', x', h, hS, hI, hX⟩ := exists_slowTime hP ε⁻¹ htriangle hx
    exact ⟨_, _, _, h.isFastSolution_comp_mul hε, by simpa using hS,
      by simpa using hI, by simpa using hX⟩
  intro Sε Iε xε h
  let slowS ε t := Sε ε (t / ε)
  let slowI ε t := Iε ε (t / ε)
  let slowX ε t := xε ε (t / ε)
  let slow ε t := (slowS ε t, slowI ε t, slowX ε t)
  have hslow ε (hε : 0 < ε) : IsSolution P ε⁻¹ (slowS ε) (slowI ε) (slowX ε) ∧
      slowS ε 0 = S₀ ∧ slowI ε 0 = I₀ ∧ slowX ε 0 = x₀ := by
    obtain ⟨hSol, hS, hI, hX⟩ := h ε hε
    exact ⟨hSol.isSolution_comp_div hε, by simpa [slowS] using hS,
      by simpa [slowI] using hI, by simpa [slowX] using hX⟩
  have near {δ : ℝ} (hδ : 0 < δ) :=
    slow_orbits_near hP htriangle hx hIc hsing hdeg hSf hslow hδ
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  constructor
  · refine ENNReal.tendsto_nhds_zero.mpr fun r hr => ?_
    by_cases ht : r = ⊤
    · exact Eventually.of_forall (fun _ => ht ▸ le_top)
    have hp : 0 < r.toReal / 3 := div_pos (ENNReal.toReal_pos hr.ne' ht) (by norm_num)
    filter_upwards [near hp, hpos] with ε he hε
    have hImage := slowTime_image hε (fun t => (Sε ε t, Iε ε t, xε ε t))
    rw [← hImage]
    exact he.1.trans (by
      rw [show (3 : ℝ) * (r.toReal / 3) = r.toReal by ring, ENNReal.ofReal_toReal ht])
  let L (ε : ℝ) : ℝ :=
    if hl : ∃ l : ℝ, Tendsto (slow ε) atTop (𝓝 (l, 0, 1)) then hl.choose else 0
  have hL ε l (hl : Tendsto (slow ε) atTop (𝓝 (l, 0, 1))) : L ε = l := by
    have hex : ∃ l : ℝ, Tendsto (slow ε) atTop (𝓝 (l, 0, 1)) := ⟨l, hl⟩
    change (if hl : ∃ l : ℝ, Tendsto (slow ε) atTop (𝓝 (l, 0, 1)) then hl.choose else 0) = l
    rw [dite_eq_left hex]
    exact congrArg Prod.fst (tendsto_nhds_unique hex.choose_spec hl)
  refine ⟨L, ?_, ?_⟩
  · filter_upwards [near zero_lt_one, hpos] with ε he hε
    obtain ⟨l, hl, -⟩ := he.2
    rw [hL ε l hl]
    have ht : Tendsto (fun t : ℝ => ε * t) atTop atTop := tendsto_id.const_mul_atTop hε
    simpa only [Function.comp_def, slow, slowS, slowI, slowX, mul_div_cancel_left₀ _ hε.ne']
      using hl.comp ht
  · refine Metric.tendsto_nhds.mpr fun r hr => ?_
    filter_upwards [near (show 0 < r / 4 by positivity)] with ε he
    obtain ⟨l, hl, hd⟩ := he.2
    rw [hL ε l hl]
    linarith

end WantedExt.Biology.Epidemiology.PolettiImitationEntryExitWanted
