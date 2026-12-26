/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
import MathlibExt.Analysis.Complex.FatouRadial
import MathlibExt.Analysis.Complex.NormalFamilies
import MathlibExt.Analysis.Complex.DiskToUpperHalfPlaneCayley
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Limits of bounded analytic functions along rotated non-tangential arcs

`MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.IsNonTangentialArc` describes arcs at `1`
inside a Stolz angle. `MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.IsBoundedAnalytic`
describes bounded analytic functions on the unit disc.
`MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.rotateSet` rotates an arc, and
`MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.fatouObstruction` states existence of a limit
along some rotation.
The private maps `MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.cayley` and
`MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.invCayley` send the disc to the upper half-plane
and back. `MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.cayley_invCayley`
verifies cancellation;
`MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.invCayley_maps` shows that `invCayley` maps
the upper half-plane `0 < w.im` into the open unit disc;
`MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.invCayley_imag`
computes it on the nonnegative imaginary axis.
`MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.cayley_stolz` bounds normalized images of Stolz
points. `MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.rescaled_limit` applies Vitali's theorem,
and `MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.stolz_limit_of_radial` upgrades radial
convergence to convergence within a Stolz region.

The proof chooses a radial limit using Fatou's theorem, rescales in the upper half-plane, applies
Vitali's theorem on the positive imaginary axis, and uses compactness of the normalized Stolz
region. Finally, it restricts the limit to the rotated arc.

## Main results

* `MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.fatouObstruction_holds`: existence of a
  limit along some rotated non-tangential arc for every bounded analytic function on the unit disc.
* `MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.conjecture_refuted`: applying the obstruction
  to the radial segment from `1` to `1 / 2` refutes the proposed failure of all rotated limits.

## References

W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 5.76 and Update 5.76, p. 112; the limit statement is
derived from the remark in Update 5.76. E. F. Collingwood and A. J. Lohwater, *The Theory of Cluster
Sets*, Cambridge Univ. Press (1966), p. 21, as cited there.
-/

@[expose] public section

open Topology Filter Set Complex MeasureTheory

namespace MathlibExt.Analysis.RudinHInfinityArcLimitsWanted

/- Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
AMR-022-5076), CC BY 4.0. -/

/-- A non-tangential arc at `1`: the injective continuous image of `[0, 1]`
with endpoint `1`, otherwise in the disc, and contained in some Stolz
angle. -/
def IsNonTangentialArc (γ : Set ℂ) : Prop :=
  (1 : ℂ) ∈ γ ∧ (∃ z ∈ γ, z ≠ 1) ∧ γ \ {1} ⊆ Metric.ball 0 1 ∧
  IsCompact γ ∧ IsConnected γ ∧
  (∃ param : ContinuousMap (Set.Icc (0 : ℝ) 1) ℂ, Function.Injective ⇑param ∧
    Set.range ⇑param = γ ∧
    param ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 1) ∧
  ∃ K : ℝ, 0 < K ∧
    ∀ z ∈ γ, ‖1 - z‖ ≤ K * (1 - ‖z‖)

/-- `g` is bounded and analytic on the unit disc. -/
def IsBoundedAnalytic (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball 0 1) ∧
  ∃ M : ℝ, ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ M

/-- Rotation of a set by angle `θ`. -/
noncomputable def rotateSet (γ : Set ℂ) (θ : ℝ) : Set ℂ :=
  (fun w => Complex.exp (θ * Complex.I) * w) '' γ

/-- **Fatou obstruction for rotated non-tangential arcs.**
For every non-tangential arc $\gamma$ at $1$ and every bounded analytic function $g$ on the unit
disc, the limit of $g$ along some rotation $e^{i\theta}\gamma$ of $\gamma$, at its endpoint
$e^{i\theta}$, exists. -/
def fatouObstruction : Prop :=
  ∀ γ : Set ℂ, IsNonTangentialArc γ →
    ∀ g : ℂ → ℂ, IsBoundedAnalytic g →
      ∃ θ : ℝ, ∃ l : ℂ, Filter.Tendsto g
        (𝓝[rotateSet γ θ \ {Complex.exp (θ * Complex.I)}]
          (Complex.exp (θ * Complex.I))) (𝓝 l)

private noncomputable def cayley (z : ℂ) : ℂ := Complex.I * (1 - z) / (1 + z)
private noncomputable def invCayley (w : ℂ) : ℂ := (Complex.I - w) / (Complex.I + w)
private theorem cayley_invCayley (z : ℂ) (hz : ‖z‖ < 1) :
    invCayley (cayley z) = z := by
  have hd : 1 + z ≠ 0 := Complex.UnitDisc.one_add_coe_ne_zero ⟨z, mem_ball_zero_iff.mpr hz⟩
  unfold invCayley cayley
  field_simp
  ring
private theorem invCayley_maps (w : ℂ) (hw : 0 < w.im) :
    ‖invCayley w‖ < 1 := by
  obtain ⟨z, hz, hzw⟩ :=
    (MathlibExt.Analysis.Complex.DiskToUpperHalfPlaneCayleyWanted.bijOn_cayley_ball_upperHalfPlane
      cayley rfl).surjOn hw
  rw [← hzw, cayley_invCayley z (mem_ball_zero_iff.mp hz)]
  exact mem_ball_zero_iff.mp hz
private theorem invCayley_imag (s : ℝ) (hs : 0 ≤ s) :
    invCayley ((s : ℂ) * Complex.I) = ((1 - s) / (1 + s) : ℝ) := by
  have hd : (1 : ℂ) + (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (by linarith : 0 < 1 + s))
  unfold invCayley
  push_cast
  apply (div_eq_iff (by
    intro h
    have hh := congrArg Complex.im h
    simp only [add_im, I_im, mul_im, ofReal_re, I_im, ofReal_im, I_re,
      mul_one, mul_zero, zero_im] at hh
    linarith)).mpr
  field_simp
private theorem cayley_stolz (z : ℂ) (K : ℝ) (hK : 0 < K) (hz : ‖z‖ < 1)
    (hz1 : z ≠ 1) (hcone : ‖1 - z‖ ≤ K * (1 - ‖z‖)) :
    0 < ‖cayley z‖ ∧ ‖cayley z / (‖cayley z‖ : ℂ)‖ ≤ 1 ∧
      1 / K ≤ (cayley z / (‖cayley z‖ : ℂ)).im := by
  have hden : 1 + z ≠ 0 :=
    Complex.UnitDisc.one_add_coe_ne_zero ⟨z, mem_ball_zero_iff.mpr hz⟩
  have hA : 0 < ‖1 + z‖ := norm_pos_iff.mpr hden
  have hB : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)
  have hnorm : ‖cayley z‖ = ‖1 - z‖ / ‖1 + z‖ := by
    simp [cayley]
  have ht : 0 < ‖cayley z‖ := by rw [hnorm]; exact div_pos hB hA
  have him : (cayley z).im = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
    unfold cayley
    rw [div_im, ← sub_div, normSq_eq_norm_sq]
    congr 1
    rw [← normSq_eq_norm_sq]
    simp only [I_mul_im, I_mul_re, sub_re, sub_im, one_re, one_im, add_re, add_im,
      zero_sub, neg_neg, zero_add, normSq_apply]
    ring
  have hnormalized : (cayley z / (‖cayley z‖ : ℂ)).im =
      (1 - ‖z‖ ^ 2) / (‖1 + z‖ * ‖1 - z‖) := by
    rw [div_ofReal_im, him, hnorm]
    field_simp
  have hAB : ‖1 + z‖ * ‖1 - z‖ ≤ K * (1 - ‖z‖ ^ 2) := by
    calc
      ‖1 + z‖ * ‖1 - z‖ ≤ (1 + ‖z‖) * (K * (1 - ‖z‖)) :=
        mul_le_mul (by simpa using norm_add_le (1 : ℂ) z) hcone (norm_nonneg _)
          (by positivity)
      _ = K * (1 - ‖z‖ ^ 2) := by ring
  refine ⟨ht, ?_, ?_⟩
  · simp [norm_real, ht.ne']
  · rw [hnormalized, div_le_div_iff₀ hK (mul_pos hA hB)]
    simpa [mul_comm] using hAB
private theorem rescaled_limit (g : ℂ → ℂ) (l : ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hM : ∃ M : ℝ, ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ M)
    (hl : Tendsto (fun r : ℝ => g (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 l))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n w => g (invCayley ((t n : ℂ) * w)))
      (fun _ => l) atTop {w : ℂ | 0 < w.im} := by
  let H : Set ℂ := {w | 0 < w.im}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected H :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  let F : ℕ → ℂ → ℂ := fun n w => g (invCayley ((t n : ℂ) * w))
  have htw : ∀ n w, w ∈ H → 0 < ((t n : ℂ) * w).im := by
    intro n w hw
    simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using mul_pos (ht n) hw
  have hden : ∀ n w, w ∈ H → Complex.I + (t n : ℂ) * w ≠ 0 := by
    intro n w hw he
    have h := congrArg Complex.im he
    simp only [add_im, I_im, zero_im] at h
    linarith [htw n w hw]
  have hF : ∀ n, DifferentiableOn ℂ (F n) H := by
    intro n
    have hmul : DifferentiableOn ℂ (fun w : ℂ => (t n : ℂ) * w) H :=
      (differentiableOn_const (t n : ℂ)).mul differentiableOn_id
    have hinv : DifferentiableOn ℂ (fun w => invCayley ((t n : ℂ) * w)) H := by
      unfold invCayley
      exact ((differentiableOn_const Complex.I).sub hmul).div
        ((differentiableOn_const Complex.I).add hmul) (hden n)
    exact hg.comp hinv (fun w hw => mem_ball_zero_iff.mpr (invCayley_maps _ (htw n w hw)))
  obtain ⟨M, hM⟩ := hM
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 (by simp))
  have hB :=
    MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
    hHo hM0 (fun n w hw => hM _ (mem_ball_zero_iff.mpr (invCayley_maps _ (htw n w hw))))
  let S : Set ℂ := (fun s : ℝ => (s : ℂ) * Complex.I) '' Ioi 0
  have hSH : S ⊆ H := by
    rintro w ⟨s, hs, rfl⟩
    simpa [H] using hs
  have hAcc : AccPt Complex.I (𝓟 S) := by
    let u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have hu : Tendsto u atTop (𝓝 Complex.I) := by
      have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa [u] using ((h1.add
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))).ofReal).mul_const Complex.I
    have hune : ∀ n, u n ≠ Complex.I := by
      intro n he
      have h := congrArg Complex.im he
      have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
      simp only [u, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
        add_zero] at h
      linarith
    have hune' : Tendsto u atTop (𝓝[≠] Complex.I) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hune⟩
    apply accPt_iff_frequently_nhdsNE.mpr
    apply hune'.frequently
    apply Frequently.of_forall
    intro n
    exact ⟨1 + 1 / ((n : ℝ) + 1), (by positivity : 0 < 1 + 1 / ((n : ℝ) + 1)), rfl⟩
  have hFS : ∀ w ∈ S, Tendsto (fun n => F n w) atTop (𝓝 l) := by
    rintro w ⟨s, hs, rfl⟩
    let r : ℕ → ℝ := fun n => (1 - t n * s) / (1 + t n * s)
    have hr : Tendsto r atTop (𝓝 1) := by
      have hts : Tendsto (fun n => t n * s) atTop (𝓝 (0 : ℝ)) := by
        simpa using ht0.mul_const s
      have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h := (h1.sub hts).div (h1.add hts) (by norm_num : (1 : ℝ) + 0 ≠ 0)
      change Tendsto r atTop (𝓝 ((1 - 0) / (1 + 0))) at h
      simpa using h
    have hrl : Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall ?_⟩
      intro n
      change (1 - t n * s) / (1 + t n * s) < 1
      have hts : 0 < t n * s := mul_pos (ht n) hs
      rw [div_lt_one (by linarith)]
      linarith
    have h := hl.comp hrl
    apply h.congr
    intro n
    change g (r n : ℂ) = g (invCayley ((t n : ℂ) * ((s : ℂ) * Complex.I)))
    rw [← mul_assoc, ← ofReal_mul, invCayley_imag _ (mul_pos (ht n) hs).le]
  obtain ⟨f, hf, hfS, hlu⟩ := MathlibExt.Analysis.Complex.NormalFamilies.vitali hHo hHc F hF hB
    hSH ⟨Complex.I, by simp [H], hAcc⟩ (fun _ => l) hFS
  have hfl : EqOn f (fun _ => l) H := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (hf.analyticOnNhd hHo) analyticOnNhd_const hHc (by simp [H] : Complex.I ∈ H)
    exact (accPt_iff_frequently_nhdsNE.mp hAcc).mono (fun w hw => hfS w hw)
  exact hlu.congr_right hfl
private theorem stolz_limit_of_radial (g : ℂ → ℂ) (l : ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hM : ∃ M : ℝ, ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ M)
    (hl : Tendsto (fun r : ℝ => g (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 l))
    (K : ℝ) (hK : 0 < K) :
    Tendsto g (𝓝[{z : ℂ | z ∈ Metric.ball 0 1 ∧ ‖1 - z‖ ≤ K * (1 - ‖z‖)}] 1)
      (𝓝 l) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have hmem := (tendsto_nhdsWithin_iff.mp hu).2
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
  rw [← tendsto_add_atTop_iff_nat N]
  let z : ℕ → ℂ := fun n => u (n + N)
  have hz : ∀ n, ‖z n‖ < 1 ∧ ‖1 - z n‖ ≤ K * (1 - ‖z n‖) := by
    intro n
    have h := hN (n + N) (Nat.le_add_left N n)
    exact ⟨mem_ball_zero_iff.mp h.1, h.2⟩
  have hz1 : ∀ n, z n ≠ 1 := by
    intro n hn
    exact (hz n).1.ne (by rw [hn, norm_one])
  have hzu : Tendsto z atTop (𝓝 1) :=
    (hu.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  let t : ℕ → ℝ := fun n => ‖cayley (z n)‖
  have ht : ∀ n, 0 < t n := fun n => (cayley_stolz (z n) K hK (hz n).1 (hz1 n) (hz n).2).1
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have hc : ContinuousAt cayley (1 : ℂ) := by
      unfold cayley
      fun_prop (disch := norm_num)
    simpa [t, cayley] using (hc.tendsto.comp hzu).norm
  have hres := rescaled_limit g l hg hM hl t ht ht0
  let C : Set ℂ := {w | ‖w‖ ≤ 1 ∧ 1 / K ≤ w.im}
  have hCc : IsCompact C := by
    have hclosed : IsClosed {w : ℂ | 1 / K ≤ w.im} :=
      isClosed_le continuous_const Complex.continuous_im
    convert (isCompact_closedBall (0 : ℂ) 1).inter_right hclosed using 1
    ext w
    simp [C, Metric.mem_closedBall, dist_zero_right]
  have hCH : C ⊆ {w : ℂ | 0 < w.im} := by
    intro w hw
    exact lt_of_lt_of_le (div_pos zero_lt_one hK) hw.2
  have huni := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hCc).mp
    (hres.mono hCH)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni ε hε] with n hn
  let w : ℂ := cayley (z n) / (t n : ℂ)
  have hw : w ∈ C := (cayley_stolz (z n) K hK (hz n).1 (hz1 n) (hz n).2).2
  have hcancel : (t n : ℂ) * w = cayley (z n) := by
    have htn : (t n : ℂ) ≠ 0 := by exact_mod_cast (ht n).ne'
    dsimp [w]
    field_simp [htn]
  have h := hn w hw
  rw [hcancel, cayley_invCayley (z n) (hz n).1, dist_comm] at h
  exact h

/--
**Bounded analytic functions have limits along some rotated arc.**
For every non-tangential arc $\gamma$ at $1$ (an injective continuous image of $[0,1]$ starting at
$1$, otherwise in the open unit disc, inside a Stolz angle $|1 - z| \le K(1 - |z|)$ with $K > 0$)
and every bounded analytic function $g$ on the unit disc, there is a real angle $\theta$ such that
the limit of $g(w)$ as $w \to e^{i\theta}$ with $w \in e^{i\theta}\gamma \setminus \{e^{i\theta}\}$
exists in $\mathbb{C}$.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 112. Problem 5.76: "Let $\gamma$ be a
non-tangential arc that lies in $\mathbb{D}$ except for one endpoint at $z = 1$, and define
$\gamma_\theta = e^{i\theta}\gamma$, $\theta \in [0, 2\pi)$. Does there exist a function
$g \in H^\infty$ such that $\lim_{z \to e^{i\theta},\, z \in \gamma_\theta} g(z)$ exists for no
value of $\theta$? (See Rudin [684].) If $\gamma$ is tangential, the answer is 'yes', see
Collingwood and Lohwater [172, p. 43]. (W. Rudin; communicated by K. F. Barth)" Update 5.76: "No
progress on this problem has been reported to us. We note that this problem is not clearly
formulated, as the general form of Fatou's theorem says that the angular limit exists for almost all
point on $\mathbb{T}$, see Collingwood and Lohwater [172, p. 21]."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 5.76 and Update 5.76, p. 112; the statement above is
derived from the remark in Update 5.76. E. F. Collingwood and A. J. Lohwater, *The Theory of Cluster
Sets*, Cambridge Univ. Press (1966), p. 21, as cited there.
-/
public theorem fatouObstruction_holds : fatouObstruction
    := by
  intro γ hγ g hg
  obtain ⟨K, hKpos, hK⟩ := hγ.2.2.2.2.2.2
  have hμ : (volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Icc]
    simp only [sub_zero, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (mul_pos (by norm_num) Real.pi_pos)
  have : (ae (volume.restrict (Icc (0 : ℝ) (2 * Real.pi)))).NeBot := ae_neBot.mpr hμ
  obtain ⟨θ, l, hl⟩ :=
    (MathlibExt.Analysis.Complex.FatouRadialWanted.fatou_radial_limit g hg.1 hg.2).exists
  let ω : ℂ := Complex.exp (θ * Complex.I)
  have hω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  let f : ℂ → ℂ := fun z => g (ω * z)
  have hmaps : MapsTo (fun z : ℂ => ω * z) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    simpa only [Metric.mem_ball, dist_zero_right, norm_mul, hω, one_mul] using hz
  have hfd : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    hg.1.comp ((differentiableOn_const ω).mul differentiableOn_id) hmaps
  have hfb : ∃ M : ℝ, ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hg.2
    exact ⟨M, fun z hz => hM _ (hmaps hz)⟩
  have hfl : Tendsto (fun r : ℝ => f (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 l) := by
    apply hl.congr
    intro r
    change g ((r : ℂ) * ω) = g (ω * (r : ℂ))
    rw [mul_comm]
  have hlim := stolz_limit_of_radial f l hfd hfb hfl K hKpos
  have hrot : Tendsto (fun z : ℂ => ω⁻¹ * z) (𝓝[rotateSet γ θ \ {ω}] ω) (𝓝 1) := by
    have hc : ContinuousAt (fun z : ℂ => ω⁻¹ * z) ω := by fun_prop
    simpa only [inv_mul_cancel₀ hω0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun z : ℂ => ω⁻¹ * z) (𝓝[rotateSet γ θ \ {ω}] ω)
      (𝓝[{z : ℂ | z ∈ Metric.ball 0 1 ∧ ‖1 - z‖ ≤ K * (1 - ‖z‖)}] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hrot, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    rcases hz with ⟨⟨w, hw, rfl⟩, hne⟩
    have hw1 : w ≠ 1 := by
      intro he
      apply hne
      simp [he, ω]
    change ω⁻¹ * (ω * w) ∈ Metric.ball 0 1 ∧
      ‖1 - ω⁻¹ * (ω * w)‖ ≤ K * (1 - ‖ω⁻¹ * (ω * w)‖)
    rw [← mul_assoc, inv_mul_cancel₀ hω0, one_mul]
    exact ⟨hγ.2.2.1 ⟨hw, hw1⟩, hK w hw⟩
  refine ⟨θ, l, (hlim.comp hmap).congr ?_⟩
  intro z
  change g (ω * (ω⁻¹ * z)) = g z
  rw [← mul_assoc, mul_inv_cancel₀ hω0, one_mul]

/-- The real segment $[1/2,1]$ in the complex plane is a non-tangential arc at $1$.

Source: ATLAS, `MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds`,
radial segment example. -/
public theorem segment_isNonTangentialArc :
    IsNonTangentialArc (Complex.ofReal '' Set.Icc (1 / 2 : ℝ) 1) := by
  refine ⟨⟨1, by norm_num, by simp⟩, ⟨(1 / 2 : ℂ), ?_, by norm_num⟩, ?_,
    isCompact_Icc.image Complex.continuous_ofReal,
    (isConnected_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)).image _
      Complex.continuous_ofReal.continuousOn, ?_, 1, zero_lt_one, ?_⟩
  · exact ⟨1 / 2, by norm_num, by norm_num⟩
  · rintro z ⟨⟨r, hr, rfl⟩, hne⟩
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hrne : r ≠ 1 := by
      intro h
      apply hne
      simp [h]
    simpa [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      using lt_of_le_of_ne hr.2 hrne
  · let param : ContinuousMap (Set.Icc (0 : ℝ) 1) ℂ :=
      ⟨fun t => Complex.ofReal (1 - (t : ℝ) / 2),
        Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.div_const 2))⟩
    refine ⟨param, ?_, ?_, ?_⟩
    · intro a b hab
      apply Subtype.ext
      have h : 1 - (a : ℝ) / 2 = 1 - (b : ℝ) / 2 := Complex.ofReal_injective hab
      linarith
    · ext z
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨1 - (t : ℝ) / 2, ?_, rfl⟩
        constructor <;> linarith [t.property.1, t.property.2]
      · rintro ⟨r, hr, rfl⟩
        refine ⟨⟨2 * (1 - r), ?_⟩, ?_⟩
        · constructor <;> linarith [hr.1, hr.2]
        · change Complex.ofReal (1 - 2 * (1 - r) / 2) = Complex.ofReal r
          congr 1
          linarith
    · change Complex.ofReal (1 - (0 : ℝ) / 2) = 1
      norm_num
  · rintro z ⟨r, hr, rfl⟩
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    have hn : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h1r]
    simp only [hn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, one_mul, le_refl]

/--
**Bounded analytic functions without limits along all rotated non-tangential arcs.**
For every non-tangential arc $\gamma$ at $1$ there is a bounded analytic function $g$ on the unit
disc whose limit along $e^{i\theta}\gamma$ at $e^{i\theta}$ fails to exist for every real $\theta$:
the answer "yes" to Problem 5.76 for every non-tangential arc.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 112. Problem 5.76: "Let $\gamma$ be a
non-tangential arc that lies in $\mathbb{D}$ except for one endpoint at $z = 1$, and define
$\gamma_\theta = e^{i\theta}\gamma$, $\theta \in [0, 2\pi)$. Does there exist a function
$g \in H^\infty$ such that $\lim_{z \to e^{i\theta},\, z \in \gamma_\theta} g(z)$ exists for no
value of $\theta$? (See Rudin [684].) If $\gamma$ is tangential, the answer is 'yes', see
Collingwood and Lohwater [172, p. 43]. (W. Rudin; communicated by K. F. Barth)" Update 5.76: "No
progress on this problem has been reported to us. We note that this problem is not clearly
formulated, as the general form of Fatou's theorem says that the angular limit exists for almost all
point on $\mathbb{T}$, see Collingwood and Lohwater [172, p. 21]."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 5.76 and Update 5.76, p. 112.
-/
def conjecture : Prop :=
  ∀ γ : Set ℂ, IsNonTangentialArc γ →
    ∃ g : ℂ → ℂ, IsBoundedAnalytic g ∧ ∀ θ : ℝ,
      ¬ ∃ l : ℂ, Filter.Tendsto g
        (𝓝[rotateSet γ θ \ {Complex.exp (θ * Complex.I)}]
          (Complex.exp (θ * Complex.I))) (𝓝 l)

/-- The negation of `conjecture` (unregistered companion). -/
def disprovedConjecture : Prop := ¬conjecture

/--
**Negation of the 'yes' answer to Hayman–Lingham Problem 5.76, as a statement.**
This is the statement that there is a non-tangential arc $\gamma$ at $1$ (an injective continuous
image of $[0,1]$ starting at $1$, otherwise in the open unit disc, inside a Stolz angle
$|1 - z| \le K(1 - |z|)$ with $K > 0$) such that for every bounded analytic function $g$ on the unit
disc there is a real angle $\theta$ for which the limit of $g(w)$ as $w \to e^{i\theta}$ with
$w \in e^{i\theta}\gamma \setminus \{e^{i\theta}\}$ exists in $\mathbb{C}$.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 112. Problem 5.76: "Let $\gamma$ be a
non-tangential arc that lies in $\mathbb{D}$ except for one endpoint at $z = 1$, and define
$\gamma_\theta = e^{i\theta}\gamma$, $\theta \in [0, 2\pi)$. Does there exist a function
$g \in H^\infty$ such that $\lim_{z \to e^{i\theta},\, z \in \gamma_\theta} g(z)$ exists for no
value of $\theta$? (See Rudin [684].) If $\gamma$ is tangential, the answer is 'yes', see
Collingwood and Lohwater [172, p. 43]. (W. Rudin; communicated by K. F. Barth)" Update 5.76: "No
progress on this problem has been reported to us. We note that this problem is not clearly
formulated, as the general form of Fatou's theorem says that the angular limit exists for almost all
point on $\mathbb{T}$, see Collingwood and Lohwater [172, p. 21]."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 5.76 and Update 5.76, p. 112; the statement above is
derived from the remark in Update 5.76. E. F. Collingwood and A. J. Lohwater, *The Theory of Cluster
Sets*, Cambridge Univ. Press (1966), p. 21, as cited there.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨g, hg, hfail⟩ := h _ segment_isNonTangentialArc
  obtain ⟨θ, hlim⟩ := fatouObstruction_holds _ segment_isNonTangentialArc g hg
  exact hfail θ hlim

end MathlibExt.Analysis.RudinHInfinityArcLimitsWanted
