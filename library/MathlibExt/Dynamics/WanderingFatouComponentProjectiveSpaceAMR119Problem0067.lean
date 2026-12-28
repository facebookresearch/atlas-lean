/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Dynamics.ProjectiveSpaceSelfMapLift
import MathlibExt.Analysis.Complex.NormalFamilies
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import MathlibExt.Analysis.Complex.SeveralVariables.LocallyUniformLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A wandering Fatou component in the projective plane

`existsWanderingFatouComponent_holds` proves SCV Problem 70 by constructing a degree-17
endomorphism of the complex projective plane. The proof uses a polynomial map with a saddle
at the origin. On an open set, one subsequence of iterates converges to the point `(1, 0)`
in the affine chart. This point maps to the origin and never returns.

The proof first relates the chordal distance to affine coordinates. The Schwarz lemma puts
the open set of bounded orbits in the Fatou cone. Vitali's theorem on complex lines extends
the constant subsequential limit across the component. An intersection of two different
forward images would then make the limit periodic.

For the construction, write `t` for the contracting multiplier. A block of `n` iterates
takes a point near the diagonal at scale `t ^ n` close to `(1, 0)`. The next iterate starts
a block of length `2 * n + 1`. We choose two polynomial coefficients and the center of the
initial neighborhood by the inverse function theorem, so the limiting return along the
diagonal has a fixed point with zero derivative. Quadratic estimates then keep each return
inside the next neighborhood.


## Attribution
Source: G. Buzzard, J. E. Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several Complex Variables
Problem List, arXiv:math/9509202 (1995), Problem 70. UnsolvedMath record UM-00800271
(`AMR-119-0067`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Dynamics.WanderingFatouComponentProjectiveSpaceAMR119Problem0067Wanted

open MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted

/-- The chordal (Fubini–Study) distance between the points `[u]` and `[v]` of `ℙᵏ`, computed on
nonzero representatives: `√(1 - |⟨u, v⟩|² / (|u|² |v|²))`, the sine of the angle between the
lines `ℂ u` and `ℂ v`. The formula takes any vectors, with division by zero read as `0`: when
`u = 0` or `v = 0` it gives `1`, which is not a distance between points of `ℙᵏ`. -/
noncomputable def chordal {k : ℕ} (u v : Fin (k + 1) → ℂ) : ℝ :=
  Real.sqrt (1 - ‖∑ i, star (u i) * v i‖ ^ 2 / ((∑ i, ‖u i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2)))

/-- The Fatou set of the self-map of `ℙᵏ` with lift `P`, as a cone in `ℂᵏ⁺¹ \ {0}`: the points
`u ≠ 0` with an open neighbourhood `N ∌ 0` on which the iterates, as maps of `ℙᵏ` measured in the
chordal distance, are equicontinuous at every point (local equicontinuity, i.e. normality). -/
def fatouCone {k : ℕ} (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ) :
    Set (Fin (k + 1) → ℂ) :=
  {u | u ≠ 0 ∧ ∃ N : Set (Fin (k + 1) → ℂ), IsOpen N ∧ u ∈ N ∧ 0 ∉ N ∧
    ∀ w ∈ N, ∀ ε > 0, ∃ δ > 0, ∀ v ∈ N, chordal v w < δ →
      ∀ n : ℕ, chordal ((liftMap P)^[n] v) ((liftMap P)^[n] w) < ε}

/-- SCV Problem List, Problem 70: some holomorphic self-map of some `ℙᵏ` of degree at least two
has a wandering Fatou component `U`, i.e. `Fⁿ(U) ∩ Fᵐ(U) = ∅` for all `n ≠ m` (stated for the cone
over `U`, a connected component of `fatouCone P`). -/
def existsWanderingFatouComponent : Prop :=
  ∃ (k d : ℕ) (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ), 2 ≤ d ∧
    IsHolomorphicSelfMapLift P d ∧ ∃ u ∈ fatouCone P, ∀ n m : ℕ, n ≠ m →
      Disjoint ((liftMap P)^[n] '' connectedComponentIn (fatouCone P) u)
        ((liftMap P)^[m] '' connectedComponentIn (fatouCone P) u)

open Filter Set Metric Topology
noncomputable section

variable {k : ℕ}
private abbrev V (k : ℕ) := Fin (k + 1) → ℂ

private abbrev eu (x : V k) : EuclideanSpace ℂ (Fin (k + 1)) := WithLp.toLp 2 x

private lemma eu_ne {x : V k} (hx : x ≠ 0) : eu x ≠ 0 :=
  fun h => hx (congrArg WithLp.ofLp h)

private lemma chordal_eq (x y : V k) :
    chordal x y = Real.sqrt (1 - ‖inner ℂ (eu x) (eu y)‖ ^ 2 /
      (‖eu x‖ ^ 2 * ‖eu y‖ ^ 2)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [chordal, dotProduct, Pi.star_apply, mul_comm]

private lemma chordal_symm (x y : V k) : chordal x y = chordal y x := by
  rw [chordal_eq, chordal_eq y, norm_inner_symm, mul_comm (‖eu x‖ ^ 2)]

private lemma chordal_smul {a : ℂ} (ha : a ≠ 0) (x y : V k) :
    chordal (a • x) y = chordal x y := by
  rw [chordal_eq, chordal_eq x, eu, WithLp.toLp_smul, inner_smul_left, norm_mul,
    RCLike.norm_conj, norm_smul, mul_pow, mul_pow, mul_assoc, mul_div_mul_left]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)

private lemma chordal_self {x : V k} (hx : x ≠ 0) : chordal x x = 0 := by
  have h := norm_ne_zero_iff.mpr (eu_ne hx)
  rw [chordal_eq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm, sq (‖eu x‖ ^ 2), div_self (by positivity), sub_self, Real.sqrt_zero]

private lemma chordal_pos {x y : V k} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ a : ℂ, a ≠ 0 → y ≠ a • x) : 0 < chordal x y := by
  have hx' := eu_ne hx
  have hy' := eu_ne hy
  have he : ‖inner ℂ (eu x) (eu y)‖ < ‖eu x‖ * ‖eu y‖ := by
    refine lt_of_le_of_ne (norm_inner_le_norm _ _) fun e => ?_
    obtain ⟨a, ha, he⟩ := (norm_inner_eq_norm_iff hx' hy').mp e
    exact h a ha (congrArg WithLp.ofLp he)
  rw [chordal_eq, Real.sqrt_pos, sub_pos, ← mul_pow, div_lt_one (by positivity)]
  exact pow_lt_pow_left₀ he (norm_nonneg _) (by decide)

private lemma chordal_cont {x y : V k} (hx : x ≠ 0) (hy : y ≠ 0) :
    ContinuousAt (fun p : V k × V k => chordal p.1 p.2) (x, y) := by
  simp only [chordal_eq, eu]
  have h1 := eu_ne hx
  have h2 := eu_ne hy
  unfold eu at h1 h2
  fun_prop (disch := simp [h1, h2])

private def chart (x : V k) : V k := (x 0)⁻¹ • x

private lemma chart_smul {a : ℂ} (ha : a ≠ 0) (x : V k) :
    chart (a • x) = chart x := by
  simp [chart, smul_smul, mul_inv_rev, ha]

private lemma chart_zero {x : V k} (hx : x 0 ≠ 0) : chart x 0 = 1 := by
  simp [chart, hx]

private lemma ne_of_coord {x : V k} (hx : x 0 ≠ 0) : x ≠ 0 :=
  fun e => hx (congrFun e 0)

private lemma chart_cont {x : V k} (hx : x 0 ≠ 0) : ContinuousAt chart x := by
  unfold chart
  exact ((continuous_apply 0).continuousAt.inv₀ hx).smul continuousAt_id

private def patch (k : ℕ) (B : ℝ) : Set (V k) :=
  closedBall 0 B ∩ {x | x 0 = 1}

private lemma patch_compact (B : ℝ) : IsCompact (patch k B) :=
  (isCompact_closedBall _ _).inter_right (isClosed_eq (continuous_apply _) continuous_const)

private lemma patch_ne {B : ℝ} {x : V k} (hx : x ∈ patch k B) : x ≠ 0 :=
  ne_of_coord (ne_zero_of_eq_one hx.2)

private lemma chart_mem {B : ℝ} {x : V k} (hx : x 0 ≠ 0) (h : ‖chart x‖ ≤ B) :
    chart x ∈ patch k B := ⟨mem_closedBall_zero_iff.mpr h, chart_zero hx⟩

private lemma chordal_chart {x y : V k} (hx : x 0 ≠ 0) (hy : y 0 ≠ 0) :
    chordal (chart x) (chart y) = chordal x y := by
  rw [chart, chart, chordal_smul (inv_ne_zero hx), chordal_symm,
    chordal_smul (inv_ne_zero hy), chordal_symm]

private lemma chart_control (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : V k, x ≠ 0 → y 0 ≠ 0 → ‖chart y‖ ≤ B →
      chordal x y < δ → x 0 ≠ 0 ∧ dist (chart x) (chart y) < ε := by
  let G : Set (V k × V k) := {p | p.1 0 ≠ 0 ∧ dist (chart p.1) p.2 < ε}
  have hG : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    change p.1 0 ≠ 0 ∧ dist (chart p.1) p.2 < ε at hp
    have h := (chart_cont hp.1).comp (continuous_fst.continuousAt (x := p))
    exact inter_mem ((continuous_apply 0).comp continuous_fst |>.continuousAt.eventually_ne hp.1)
      ((h.dist continuous_snd.continuousAt).eventually (gt_mem_nhds hp.2))
  let K := (sphere (0 : V k) 1 ×ˢ patch k B) ∩ Gᶜ
  have hK : IsCompact K :=
    ((isCompact_sphere _ _).prod (patch_compact (k := k) B)).inter_right hG.isClosed_compl
  have hn : ∀ p ∈ K, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, -⟩
    exact ⟨norm_ne_zero_iff.mp (ne_zero_of_eq_one (by simpa [mem_sphere] using hx)), patch_ne hy⟩
  have hb : ∃ δ > 0, ∀ p ∈ K, δ ≤ chordal p.1 p.2 := by
    by_cases h : K.Nonempty
    · obtain ⟨p, hp, hm⟩ := hK.exists_isMinOn h
        (f := fun p => chordal p.1 p.2)
        (fun q hq => (chordal_cont (hn q hq).1 (hn q hq).2).continuousWithinAt)
      refine ⟨_, chordal_pos (hn p hp).1 (hn p hp).2 ?_, fun q hq => hm hq⟩
      intro a ha he
      have h1 : p.2 0 = 1 := hp.1.2.2
      have h0 : p.1 0 ≠ 0 := by
        intro e
        simp [he, e] at h1
      have hc : chart p.1 = p.2 := by
        rw [← chart_smul ha, ← he, chart, h1, inv_one, one_smul]
      exact hp.2 ⟨h0, by rw [hc, dist_self]; exact hε⟩
    · exact ⟨1, one_pos, fun p hp => (h ⟨p, hp⟩).elim⟩
  obtain ⟨δ, hδ, hd⟩ := hb
  refine ⟨δ, hδ, ?_⟩
  intro x y hx hy hyB hxy
  let a := ((‖x‖ : ℂ))⁻¹
  have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hx)
  have hx' : a • x ∈ sphere (0 : V k) 1 := by
    simp [norm_smul, a, hx]
  have hg : (a • x, chart y) ∈ G := by
    by_contra hh
    have he := hd (a • x, chart y) ⟨⟨hx', chart_mem hy hyB⟩, hh⟩
    change δ ≤ chordal (a • x) (chart y) at he
    rw [chordal_smul ha, chordal_symm, chart, chordal_smul (inv_ne_zero hy),
      chordal_symm] at he
    exact hxy.not_ge he
  change (a • x) 0 ≠ 0 ∧ dist (chart (a • x)) (chart y) < ε at hg
  simpa [chart_smul ha, ha] using hg

private lemma chordal_control (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : V k, x 0 ≠ 0 → y 0 ≠ 0 → ‖chart x‖ ≤ B → ‖chart y‖ ≤ B →
      dist (chart x) (chart y) < δ → chordal x y < ε := by
  have hk := (patch_compact (k := k) B).prod (patch_compact (k := k) B)
  have hu := hk.uniformContinuousOn_of_continuous
    (f := fun p => chordal p.1 p.2)
    (by
      intro p hp
      exact (chordal_cont (x := p.1) (y := p.2) (patch_ne hp.1)
        (patch_ne hp.2)).continuousWithinAt)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y hx hy hB hC hxy
  have hx' := chart_mem hx hB
  have hy' := chart_mem hy hC
  have h := hd (chart x, chart y) ⟨hx', hy'⟩ (chart y, chart y) ⟨hy', hy'⟩
    (by simpa [Prod.dist_eq, hδ] using hxy)
  change dist (chordal (chart x) (chart y)) (chordal (chart y) (chart y)) < ε at h
  rw [chordal_chart hx hy, chordal_self (patch_ne hy'), dist_zero_right] at h
  exact (le_abs_self _).trans_lt h

private abbrev Lift (k : ℕ) := Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ

private def affine (P : Lift k) (n : ℕ) (x : V k) : V k :=
  chart ((liftMap P)^[n] x)

private lemma bounded_fatou {P : Lift k} {U : Set (V k)} {B : ℝ}
    (ho : IsOpen U)
    (hf : ∀ x ∈ U, ∀ n, (liftMap P)^[n] x 0 ≠ 0 ∧ ‖affine P n x‖ ≤ B)
    (hd : ∀ n, DifferentiableOn ℂ (affine P n) U)
    (hs : ∀ x ∈ U, ∀ y ∈ U, ∀ n, affine P n (y 0 • chart x) = affine P n x) :
    U ⊆ fatouCone P := by
  have hn : ∀ x ∈ U, x 0 ≠ 0 := fun x hx => (hf x hx 0).1
  intro u hu
  refine ⟨ne_of_coord (hn u hu), U, ho, hu, fun h => hn 0 h rfl, ?_⟩
  intro w hw ε hε
  obtain ⟨η, hη, hch⟩ := chordal_control (k := k) B hε
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho w hw
  have hw' := hn w hw
  have he : w 0 • chart w = w := smul_inv_smul₀ hw' w
  have ht : ContinuousAt (fun v : V k => w 0 • v) (chart w) :=
    by fun_prop
  have hl : Tendsto (fun v : V k => w 0 • v) (𝓝 (chart w)) (𝓝 w) := by
    simpa only [ContinuousAt, he] using ht
  have ht' := (hl.eventually (ball_mem_nhds w hr)).and
    (((tendsto_const_nhds (x := 2 * B / r)).mul (hl.dist tendsto_const_nhds)).eventually
      (gt_mem_nhds (show 2 * B / r * dist w w < η by simpa using hη)))
  obtain ⟨s, hs', hs''⟩ := Metric.eventually_nhds_iff.mp ht'
  obtain ⟨δ, hδ, hc⟩ := chart_control (k := k) B hs'
  refine ⟨δ, hδ, ?_⟩
  intro v hv hvw n
  obtain ⟨hz, hsmall⟩ := hs'' (hc v w (ne_of_coord (hn v hv)) hw' (hf w hw 0).2 hvw).2
  have hm : MapsTo (affine P n) (ball w r) (closedBall (affine P n w) (2 * B)) := by
    intro z hz'
    apply mem_closedBall.mpr
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hf z (hsub hz') n).2 (hf w hw n).2)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hd n).mono hsub) hm hz
  rw [hs v hv w hw n] at h
  exact hch _ _ (hf v hv n).1 (hf w hw n).1 (hf v hv n).2 (hf w hw n).2 (h.trans_lt hsmall)

open MathlibExt.Analysis.Complex.NormalFamilies

private lemma extend_disk {f : ℕ → ℂ → ℂ} {a : ℂ} {B : ℝ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 2))
    (hb : ∀ n, ∀ z ∈ ball (0 : ℂ) 2, ‖f n z‖ ≤ B)
    (hl : ∀ᶠ z in 𝓝 (0 : ℂ), Tendsto (fun n => f n z) atTop (𝓝 a)) :
    Tendsto (fun n => f n 1) atTop (𝓝 a) := by
  let S := {z ∈ ball (0 : ℂ) 2 | Tendsto (fun n => f n z) atTop (𝓝 a)}
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by norm_num
  have hs : S ∈ 𝓝 (0 : ℂ) := inter_mem (isOpen_ball.mem_nhds h0) hl
  have ha : AccPt 0 (𝓟 S) :=
    accPt_iff_frequently_nhdsNE.mpr (Filter.Eventually.frequently (mem_nhdsWithin_of_mem_nhds hs))
  have hB : IsLocallyUniformlyBoundedOn (ball 0 2) f :=
    fun _ hx => ⟨_, isOpen_ball, hx, Subset.rfl, B,
      (norm_nonneg _).trans (hb 0 0 h0), hb⟩
  have hc := (convex_ball (0 : ℂ) (2 : ℝ)).isPreconnected
  obtain ⟨g, hg, he, ht⟩ := vitali isOpen_ball hc f hf hB
    (show S ⊆ ball 0 2 from fun _ hz => hz.1) ⟨0, h0, ha⟩ (fun _ => a) (fun _ hz => hz.2)
  have hga : EqOn g (fun _ => a) (ball 0 2) :=
    (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hc h0 (Filter.eventually_of_mem hs fun z hz => he z hz)
  simpa only [hga h1] using ht.tendsto_at h1

private lemma extend_ball {f : ℕ → V k → V k} {a x : V k} {B r : ℝ} (hr : 0 < r)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball x r))
    (hb : ∀ n, ∀ z ∈ ball x r, ‖f n z‖ ≤ B)
    {y : V k} (hy : y ∈ ball x (r / 5))
    (hl : ∀ᶠ z in 𝓝 y, Tendsto (fun n => f n z) atTop (𝓝 a)) :
    ∀ᶠ z in 𝓝 x, Tendsto (fun n => f n z) atTop (𝓝 a) := by
  filter_upwards [ball_mem_nhds x (show 0 < r / 5 by positivity)] with z hz
  let L : ℂ → V k := fun t => y + t • (z - y)
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hm : MapsTo L (ball 0 2) (ball x r) := by
    intro t ht
    have htz : ‖t‖ < 2 := by simpa using ht
    apply mem_ball.mpr
    have hd : dist (L t) y ≤ 2 * dist z y := by
      unfold L
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, dist_eq_norm]
      exact mul_le_mul_of_nonneg_right htz.le (norm_nonneg _)
    linarith [dist_triangle (L t) y x, dist_triangle_right z y x, mem_ball.mp hy, mem_ball.mp hz]
  rw [tendsto_pi_nhds]
  intro i
  have h0 : L 0 = y := by simp [L]
  have h1 : L 1 = z := by simp [L]
  have hlim : Tendsto L (𝓝 0) (𝓝 y) := h0 ▸ hL.continuous.continuousAt
  have hh := extend_disk (f := fun n t => f n (L t) i) (a := a i)
    (fun n => (show Differentiable ℂ (fun v : V k => v i) by fun_prop).comp_differentiableOn
      ((hf n).comp hL.differentiableOn hm))
    (fun n t ht => (norm_le_pi_norm (f n (L t)) i).trans (hb n _ (hm ht)))
    ((hlim.eventually hl).mono fun _ h => tendsto_pi_nhds.mp h i)
  simpa only [h1] using hh

private lemma lift_diff (P : Lift k) : Differentiable ℂ (liftMap P) := by
  apply differentiable_pi.mpr
  intro i
  change Differentiable ℂ (fun x : V k => MvPolynomial.eval x (P i))
  induction P i using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply n)

private lemma affine_diff (P : Lift k) (n : ℕ) {S : Set (V k)}
    (h : ∀ x ∈ S, (liftMap P)^[n] x 0 ≠ 0) :
    DifferentiableOn ℂ (affine P n) S := by
  have hd := (lift_diff P).iterate n
  have he := differentiable_pi.mp hd 0
  exact fun x hx => (((he x).inv (h x hx)).smul (hd x)).differentiableWithinAt

variable {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ} {d : ℕ}

private lemma iterate_ne (hP : IsHolomorphicSelfMapLift P d) {x : V k} (hx : x ≠ 0)
    (n : ℕ) : (liftMap P)^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (hP.2 _ h)

private lemma affine_smul (hP : IsHolomorphicSelfMapLift P d) {a : ℂ} (ha : a ≠ 0)
    (n : ℕ) (x : V k) : affine P n (a • x) = affine P n x := by
  induction n generalizing a x with
  | zero => exact chart_smul ha x
  | succ n ih =>
    have he : liftMap P (a • x) = (a ^ d) • liftMap P x :=
      funext fun i => (hP.1 i).eval_smul a x
    change affine P n (liftMap P (a • x)) = affine P n (liftMap P x)
    rw [he, ih (pow_ne_zero _ ha)]

private lemma near_fatou {x : V k} (hx : x ∈ fatouCone P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, y ≠ 0 ∧
      ∀ n : ℕ, chordal ((liftMap P)^[n] y) ((liftMap P)^[n] x) < ε := by
  obtain ⟨h0, U, ho, hu, hu0, he⟩ := hx
  obtain ⟨δ, hδ, hd⟩ := he x hu ε hε
  have h : ContinuousAt (fun y => chordal y x) x :=
    (chordal_cont h0 h0).comp (f := fun y => (y, x)) (by fun_prop)
  filter_upwards [ho.mem_nhds hu, h.eventually (gt_mem_nhds
    (show chordal x x < δ by rwa [chordal_self h0]))] with y hy hd'
  exact ⟨fun e => hu0 (e ▸ hy), hd y hy hd'⟩

private lemma bound_near {x y : V k} {B : ℝ} (hb : ‖chart y‖ ≤ B)
    (hc : x 0 ≠ 0 ∧ dist (chart x) (chart y) < 1) :
    x 0 ≠ 0 ∧ ‖chart x‖ ≤ B + 1 := by
  refine ⟨hc.1, ?_⟩
  have ht := dist_triangle (chart x) (chart y) 0
  rw [dist_zero_right, dist_zero_right] at ht
  linarith [hc.2]

private def converges (P : Lift k) (s : ℕ → ℕ) (a : V k) : Set (V k) :=
  {x | Tendsto (fun j => affine P (s j) x) atTop (𝓝 a)}

private lemma extend_component (hP : IsHolomorphicSelfMapLift P d) {s : ℕ → ℕ} {a : V k}
    (ha : a 0 = 1) {u : V k} (hu : u ∈ fatouCone P)
    (hc : u ∈ interior (converges P s a)) :
    connectedComponentIn (fatouCone P) u ⊆ converges P s a := by
  apply Set.Subset.trans _ interior_subset
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_interior
    ⟨u, mem_connectedComponentIn hu, hc⟩
  rintro x ⟨hx, hx'⟩
  have hxf : x ∈ fatouCone P := connectedComponentIn_subset _ _ hx'
  obtain ⟨δ, hδ, hd⟩ := chart_control (k := k) (‖a‖ + 1) one_pos
  obtain ⟨y, ⟨hy, hxy⟩, hy'⟩ := mem_closure_iff_nhds.mp hx _ (near_fatou hxf hδ)
  have hyt : Tendsto (fun j => affine P (s j) y) atTop (𝓝 a) := interior_subset hy'
  have h0 : ∀ᶠ j in atTop, affine P (s j) y 0 ≠ 0 :=
    (tendsto_pi_nhds.mp hyt 0).eventually_ne (ne_zero_of_eq_one ha)
  have h1 := hyt.norm.eventually_le_const (lt_add_one ‖a‖)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.and h1)
  have hxb : ∀ j ≥ N, (liftMap P)^[s j] x 0 ≠ 0 ∧ ‖affine P (s j) x‖ ≤ ‖a‖ + 1 + 1 := by
    intro j hj
    obtain ⟨h, hb⟩ := hN j hj
    have hn : (liftMap P)^[s j] y 0 ≠ 0 := by
      intro he
      simp [affine, chart, he] at h
    have hn' := iterate_ne hP hxf.1 (s j)
    exact bound_near hb (hd _ _ hn' hn hb (by rw [chordal_symm]; exact hxy _))
  obtain ⟨η, hη, he⟩ := chart_control (k := k) (‖a‖ + 1 + 1) one_pos
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp (near_fatou hxf hη)
  have hloc : ∀ j, ∀ z ∈ ball x r,
      (liftMap P)^[s (j + N)] z 0 ≠ 0 ∧ ‖affine P (s (j + N)) z‖ ≤ ‖a‖ + 1 + 1 + 1 := by
    intro j z hz
    obtain ⟨hz', hzx⟩ := hr' (mem_ball.mp hz)
    obtain ⟨hn, hb⟩ := hxb (j + N) (Nat.le_add_left _ _)
    have hn' := iterate_ne hP hz' (s (j + N))
    exact bound_near hb (he _ _ hn' hn hb (hzx _))
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp hx _
    (ball_mem_nhds x (show 0 < r / 5 by positivity))
  apply mem_interior_iff_mem_nhds.mpr
  have hwc : ∀ᶠ z in 𝓝 w, z ∈ converges P s a := mem_interior_iff_mem_nhds.mp hw'
  have h := extend_ball (f := fun j => affine P (s (j + N))) (a := a) hr
    (fun j => affine_diff P _ fun z hz => (hloc j z hz).1)
    (fun j z hz => (hloc j z hz).2) hw
    (hwc.mono fun z hz => (tendsto_add_atTop_iff_nat N).mpr hz)
  exact h.mono fun z hz => (tendsto_add_atTop_iff_nat N).mp hz

private lemma no_return (hP : IsHolomorphicSelfMapLift P d) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {a x y : V k} (ha : a 0 = 1)
    (hx : x ∈ converges P s a) (hy : y ∈ converges P s a)
    {n m : ℕ} (hm : m < n) (he : (liftMap P)^[n] x = (liftMap P)^[m] y)
    (hn : (liftMap P)^[n - m] a 0 ≠ 0) : affine P (n - m) a = a := by
  have hc : ContinuousAt (affine P (n - m)) a :=
    (chart_cont hn).comp ((lift_diff P).iterate _).continuous.continuousAt
  change Tendsto (fun j => affine P (s j) x) atTop (𝓝 a) at hx
  change Tendsto (fun j => affine P (s j) y) atTop (𝓝 a) at hy
  apply tendsto_nhds_unique (hc.tendsto.comp hx)
  apply hy.congr'
  filter_upwards [hs.eventually (eventually_ge_atTop m),
    (tendsto_pi_nhds.mp hx 0).eventually_ne (ne_zero_of_eq_one ha)] with j hj hj'
  have hv : (liftMap P)^[s j] x 0 ≠ 0 := by
    intro h
    simp [affine, chart, h] at hj'
  change affine P (s j) y =
    affine P (n - m) ((_ : ℂ) • (liftMap P)^[s j] x)
  rw [affine_smul hP (inv_ne_zero hv)]
  unfold affine
  rw [← Function.iterate_add_apply, show n - m + s j = s j - m + n by omega,
    Function.iterate_add_apply, he, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]

/-- A bounded open family of affine orbits with a common nonperiodic subsequential limit
gives a wandering Fatou component. The zeroth coordinate is the homogenizing coordinate. -/
private theorem wandering_of_bounded_orbits (hd : 2 ≤ d) (hP : IsHolomorphicSelfMapLift P d)
    {U : Set (Fin (k + 1) → ℂ)} (ho : IsOpen U) (hu : U.Nonempty)
    {B : ℝ} (hb : ∀ x ∈ U, ∀ n : ℕ, (liftMap P)^[n] x 0 ≠ 0 ∧
      ‖(((liftMap P)^[n] x 0)⁻¹ • (liftMap P)^[n] x)‖ ≤ B)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {a : Fin (k + 1) → ℂ} (ha : a 0 = 1)
    (hl : ∀ x ∈ U, Tendsto (fun j => (((liftMap P)^[s j] x 0)⁻¹ • (liftMap P)^[s j] x))
      atTop (𝓝 a))
    (hn : ∀ n : ℕ, 0 < n → (liftMap P)^[n] a 0 ≠ 0 ∧
      (((liftMap P)^[n] a 0)⁻¹ • (liftMap P)^[n] a) ≠ a) :
    existsWanderingFatouComponent := by
  obtain ⟨u, hu⟩ := hu
  have huf : u ∈ fatouCone P := by
    refine bounded_fatou ho hb (fun n => affine_diff P n (fun x hx => (hb x hx n).1))
      ?_ hu
    intro x hx y hy n
    rw [affine_smul hP (show y 0 ≠ 0 from (hb y hy 0).1), chart,
      affine_smul hP (inv_ne_zero (show x 0 ≠ 0 from (hb x hx 0).1))]
  have hlim := extend_component (s := s) hP ha huf
    (interior_maximal (show U ⊆ converges P s a from hl) ho hu)
  refine ⟨k, d, P, hd, hP, u, huf, ?_⟩
  intro n m hnm
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  rcases lt_or_gt_of_ne hnm with h | h
  · obtain ⟨h0, h1⟩ := hn (m - n) (Nat.sub_pos_of_lt h)
    exact h1 (no_return hP hs ha (hlim hy) (hlim hx) h he h0)
  · obtain ⟨h0, h1⟩ := hn (n - m) (Nat.sub_pos_of_lt h)
    exact h1 (no_return hP hs ha (hlim hx) (hlim hy) h he.symm h0)

private abbrev Pair := ℂ × ℂ
private abbrev Param := ℂ × Pair

private def H (b : Pair) (z : ℂ) := 1 + b.1 * z + b.2 * z ^ 2

private def out (b : Pair) (p : Pair) := p.2 * H b p.1

private def poly (u : Param) (p : Pair) : Pair :=
  (u.1⁻¹ * p.1 * (1 - p.1) ^ 16 + u.1 * out u.2 p * (1 - (1 - p.1) ^ 8),
    u.1 * p.2 * (H u.2 p.1 + p.2 ^ 16))

private def G (z : ℂ) := (2 - z) * (1 + (1 - z) ^ 2) * (1 + (1 - z) ^ 4)

private lemma G_eq (z : ℂ) : z * G z = 1 - (1 - z) ^ 8 := by
  unfold G
  ring

-- With input scales (r, s), the output scales are (r / t, t * s). Factoring
-- 1 - (1 - z)^8 as z * G(z) removes the apparent division by r in the first coordinate.
private def step (u : Param) (r s : ℂ) (p : Pair) : Pair :=
  (p.1 * (1 - r * p.1) ^ 16 + u.1 ^ 2 * s * p.2 * H u.2 (r * p.1) * p.1 * G (r * p.1),
    p.2 * (H u.2 (r * p.1) + (s * p.2) ^ 16))

private lemma step_zero (u : Param) (p : Pair) : step u 0 0 p = p := by
  simp [step, H]

private def block : ℕ → Param → ℂ → Pair → Pair
  | 0, _, _, p => p
  | n + 1, u, s, p => block n u (u.1 * s) (step u (u.1 ^ (n + 1)) s p)

private lemma block_diff (n : ℕ) :
    Differentiable ℂ (fun v : Param × ℂ × Pair => block n v.1 v.2.1 v.2.2) := by
  induction n with
  | zero => simp only [block]; fun_prop
  | succ n ih =>
    exact ih.comp (f := fun v : Param × ℂ × Pair =>
      (v.1, v.1.1 * v.2.1, step v.1 (v.1.1 ^ (n + 1)) v.2.1 v.2.2))
      (by unfold step H G; fun_prop)

private lemma step_control :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : Param) (p : Pair) (r s : ℂ), ‖u‖ ≤ 2 → ‖p‖ ≤ 4 →
      ‖r‖ < 1 → ‖s‖ < 1 → dist (step u r s p) p ≤ C * (‖r‖ + ‖s‖) := by
  let f := fun v : Param × Pair × Pair => step v.1 v.2.2.1 v.2.2.2 v.2.1 - v.2.1
  obtain ⟨C, hC⟩ := (isCompact_closedBall 0 4).exists_bound_of_continuousOn
    (f := f) (by unfold f step H G; fun_prop)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro u p r s hu hp hr hs
  let g := fun v : Pair => step u v.1 v.2 p
  have h0 : g 0 = p := step_zero u p
  have hm : MapsTo g (ball 0 1) (closedBall (g 0) (max 1 C)) := by
    intro v hv
    rw [h0, mem_closedBall, dist_eq_norm]
    apply le_trans (hC (u, p, v) _) (le_max_right _ _)
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def (p, v)]
    exact max_le (hu.trans (by norm_num)) (max_le hp
      ((mem_ball_zero_iff.mp hv).le.trans (by norm_num)))
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (by unfold g step H G; fun_prop) hm
    (show (r, s) ∈ ball (0 : Pair) 1 from mem_ball_zero_iff.mpr (max_lt hr hs))
  rw [h0, div_one, dist_zero_right, Prod.norm_def] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    (le_trans zero_le_one (le_max_left _ _)))

private def region (q : ℝ) : Set (Param × Pair) :=
  {v | ‖v.1.1‖ < q ∧ ‖v.1.2‖ < 2 ∧ ‖v.2‖ < 2}

private lemma region_open (q : ℝ) : IsOpen (region q) := by
  exact (isOpen_lt (show Continuous (fun v : Param × Pair => ‖v.1.1‖) by fun_prop)
    (continuous_const (y := q))).inter
    ((isOpen_lt (show Continuous (fun v : Param × Pair => ‖v.1.2‖) by fun_prop)
      (continuous_const (y := 2))).inter (isOpen_lt
      (show Continuous (fun v : Param × Pair => ‖v.2‖) by fun_prop) (continuous_const (y := 2))))

private lemma uniform_block :
    ∃ q : ℝ, 0 < q ∧ q < 1 / 2 ∧ ∀ (u : Param), ‖u.1‖ < q → ‖u.2‖ < 2 →
      ∀ n (s : ℂ) (p : Pair), ‖s‖ < q → ‖p‖ ≤ 3 → ‖block n u s p‖ ≤ 4 := by
  obtain ⟨C, hC, hc⟩ := step_control
  have hc0 : 0 < C := by linarith
  let q := 1 / (8 * C)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 / 2 := by unfold q; rw [div_lt_iff₀ (by positivity)]; linarith
  refine ⟨q, hq, hq', ?_⟩
  intro u hu hb
  have hu1 : ‖u.1‖ < 1 / 2 := hu.trans hq'
  have hu2 : ‖u‖ ≤ 2 := max_le (by linarith) hb.le
  have aux (n : ℕ) (s : ℂ) (p : Pair) (hs : ‖s‖ < q)
      (hp : ‖p‖ + 2 * C * (q - ‖u.1‖ ^ (n + 1) + ‖s‖) ≤ 4) :
      ‖block n u s p‖ ≤ 4 := by
    have ht : ‖u.1‖ ^ (n + 1) < q :=
      (pow_le_of_le_one (norm_nonneg _) (by linarith : ‖u.1‖ ≤ 1)
        (Nat.succ_ne_zero n)).trans_lt hu
    have hp' : ‖p‖ ≤ 4 := (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (by linarith [norm_nonneg s] : 0 ≤ q - ‖u.1‖ ^ (n + 1) + ‖s‖))).trans hp
    induction n generalizing s p with
    | zero => exact hp'
    | succ n ih =>
      have h := hc u p (u.1 ^ (n + 1)) s hu2 hp' (by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (by linarith) (by omega))
        (by linarith)
      rw [norm_pow, dist_eq_norm] at h
      have he := (norm_sub_norm_le (step u (u.1 ^ (n + 1)) s p) p).trans h
      have ht' : ‖u.1‖ ^ (n + 1) < q :=
        (pow_le_of_le_one (norm_nonneg _) (by linarith : ‖u.1‖ ≤ 1)
          (Nat.succ_ne_zero n)).trans_lt hu
      have hs' : ‖u.1 * s‖ < q := by
        rw [norm_mul]
        nlinarith [norm_nonneg s]
      have hnext : ‖step u (u.1 ^ (n + 1)) s p‖ +
          2 * C * (q - ‖u.1‖ ^ (n + 1) + ‖u.1 * s‖) ≤ 4 := by
        rw [norm_mul]
        rw [pow_succ _ (n + 1)] at hp
        linarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * ‖u.1‖)
          (by positivity : 0 ≤ C * (‖u.1‖ ^ (n + 1) + ‖s‖))]
      exact ih _ _ hs' hnext ht' ((le_add_of_nonneg_right
        (mul_nonneg (by positivity) (by linarith [norm_nonneg (u.1 * s)] :
          0 ≤ q - ‖u.1‖ ^ (n + 1) + ‖u.1 * s‖))).trans hnext)
  intro n s p hs hp
  apply aux _ _ _ hs
  have h : 8 * C * q = 1 := by unfold q; field_simp
  linarith [mul_nonneg hc0.le (sub_nonneg.mpr hs.le),
    show 0 ≤ C * ‖u.1‖ ^ (n + 1) by positivity]

private def approx (n : ℕ) (v : Param × Pair) := block n v.1 0 v.2

-- First set the second scale to zero. Increasing the block length by one prepends a
-- step close to the identity. The Schwarz estimate for the rest of the block is uniform
-- in its length and also controls the change from zero to the actual second scale.
private lemma limit_block :
    ∃ (q C : ℝ) (L : Param × Pair → Pair), 0 < q ∧ q < 1 / 2 ∧ 0 < C ∧
      ContDiffOn ℂ 2 L (region q) ∧
      (∀ b p, ((0, b), p) ∈ region q → L ((0, b), p) = p) ∧
      ∀ (u : Param) (p : Pair), (u, p) ∈ region q → ∀ n : ℕ, 0 < n →
        dist (block n u (u.1 ^ n) p) (L (u, p)) ≤ C * ‖u.1‖ ^ n := by
  obtain ⟨R, hR, hR', hb⟩ := uniform_block
  obtain ⟨M, hM, hm⟩ := step_control
  have hm0 : 0 < M := by linarith
  let q := min R (R / M)
  have hq : 0 < q := by unfold q; positivity
  have hqr : q ≤ R := min_le_left _ _
  have hq' : q < 1 / 2 := hqr.trans_lt hR'
  let K := 8 / R
  have hk : 0 < K := by unfold K; positivity
  have close (u : Param) (p : Pair) (h : (u, p) ∈ region q) (n : ℕ)
      (w : ℂ × Pair) (hw : dist w (0, p) < R) :
      dist (block n u w.1 w.2) (approx n (u, p)) ≤ K * dist w (0, p) := by
    obtain ⟨ht, hu, hp⟩ := h
    change ‖u.1‖ < q at ht
    change ‖p‖ < 2 at hp
    let f := fun v : ℂ × Pair => block n u v.1 v.2
    have hf : Differentiable ℂ f :=
      (block_diff n).comp (show Differentiable ℂ (fun v : ℂ × Pair => (u, v)) by fun_prop)
    have hd (v : ℂ × Pair) (hv : v ∈ ball (0, p) R) : ‖f v‖ ≤ 4 := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hv
      apply hb u (ht.trans_le hqr) hu n _ _ hv.1
      have hh := norm_sub_norm_le v.2 p
      rw [← dist_eq_norm] at hh
      linarith [hv.2]
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn _ (mem_ball.mpr hw)
    intro v hv
    apply mem_closedBall.mpr
    exact (dist_le_norm_add_norm _ _).trans
      (by linarith [hd v hv, hd (0, p) (mem_ball_self hR)])
  have diff (v : Param × Pair) (hv : v ∈ region q) (n : ℕ) :
      dist (approx n v) (approx (n + 1) v) ≤ K * M * ‖v.1.1‖ ^ n := by
    rcases v with ⟨u, p⟩
    have ht : ‖u.1‖ < q := hv.1
    have ht1 : ‖u.1‖ < 1 := by linarith
    have hp : ‖p‖ < 2 := hv.2.2
    have hh := hm u p (u.1 ^ (n + 1)) 0 (max_le (by linarith) hv.2.1.le) (by linarith)
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht1 (by omega)) (by simp)
    rw [norm_zero, add_zero, norm_pow] at hh
    have hr : M * ‖u.1‖ ^ (n + 1) < R := by
      rw [mul_comm, ← lt_div_iff₀ hm0]
      exact (pow_le_of_le_one (norm_nonneg _) ht1.le (Nat.succ_ne_zero n)).trans_lt
        (ht.trans_le (min_le_right _ _))
    rw [dist_comm]
    simp only [approx, block, mul_zero]
    have he := close u p hv n (0, step u (u.1 ^ (n + 1)) 0 p) (by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hR, hh.trans_lt hr⟩)
    rw [Prod.dist_eq (x := ((0 : ℂ), _)), dist_self, max_eq_right dist_nonneg] at he
    apply he.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) ht1.le (Nat.le_succ _)) hm0.le)) hk.le
  let L (v : Param × Pair) := limUnder atTop (fun n => approx n v)
  have err (v : Param × Pair) (hv : v ∈ region q) (n : ℕ) :
      dist (approx n v) (L v) ≤ 2 * (K * M) * ‖v.1.1‖ ^ n := by
    have ht : ‖v.1.1‖ < 1 / 2 := hv.1.trans hq'
    have ht1 : ‖v.1.1‖ < 1 := by linarith
    have hl := (cauchySeq_of_le_geometric _ _ ht1 (diff v hv)).tendsto_limUnder
    apply (dist_le_of_le_geometric_of_tendsto _ _ ht1 (diff v hv) hl n).trans
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_nonneg (by positivity : 0 ≤ K * M * ‖v.1.1‖ ^ n)
      (by linarith : 0 ≤ 1 - 2 * ‖v.1.1‖)]
  have hconv : TendstoUniformlyOn approx L atTop (region q) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le
      (by linarith : q < 1)).const_mul (2 * (K * M))
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn v hv
    rw [dist_comm]
    exact (err v hv n).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hv.1.le _) (by positivity)) hn)
  refine ⟨q, K + 2 * (K * M), L, hq, hq', by positivity, ?_, ?_, ?_⟩
  · apply MathlibExt.SeveralComplexVariables.contDiffOn_of_tendstoLocallyUniformlyOn
      hconv.tendstoLocallyUniformlyOn _ (region_open q)
    exact Eventually.of_forall fun n => ((block_diff n).comp (show
      Differentiable ℂ (fun v : Param × Pair => (v.1, (0 : ℂ), v.2)) by fun_prop)).differentiableOn
  · intro b p h
    have he := err _ h 1
    simpa [approx, block, step_zero, eq_comm] using he
  · intro u p h n hn
    have ht : ‖u.1‖ < q := h.1
    have hh := close u p h n (u.1 ^ n, p) (by
      rw [Prod.dist_eq, dist_zero_right, dist_self, norm_pow]
      exact max_lt ((pow_le_of_le_one (norm_nonneg _) (by linarith : ‖u.1‖ ≤ 1)
        hn.ne').trans_lt (ht.trans_le hqr)) hR)
    rw [Prod.dist_eq (x := (u.1 ^ n, p)), dist_zero_right, norm_pow, dist_self,
      max_eq_left (by positivity)] at hh
    rw [add_mul]
    exact (dist_triangle _ (approx n (u, p)) _).trans (add_le_add hh (err _ h n))

private abbrev Space := Param × ℂ

private def diag (v : Space) : Param × Pair := (v.1, v.2, v.2)

private def amp (L : Param × Pair → Pair) (v : Space) :=
  out v.1.2 (L (diag v))

private def slope (L : Param × Pair → Pair) (v : Space) :=
  fderiv ℂ (amp L) v (0, 1)

-- The four outputs prescribe t, the exit coordinate, the displacement on the
-- diagonal and the derivative of that return. At t = 0 the block limit is the identity.
private def equations (L : Param × Pair → Pair) (v : Space) : Space :=
  ((v.1.1, (L (diag v)).1, amp L v - v.2), slope L v)

private def center : Space := ((0, 1, -1), 1)

private lemma amp_diff {L : Param × Pair → Pair} {v : Space}
    (h : ContDiffAt ℂ 2 L (diag v)) : ContDiffAt ℂ 2 (amp L) v := by
  have hi : ContDiffAt ℂ 2 (fun w => L (diag w)) v :=
    h.comp v (by unfold diag; fun_prop)
  exact hi.snd.mul ((contDiffAt_const.add
    ((show ContDiffAt ℂ 2 (fun w : Space => w.1.2.1) v by fun_prop).mul hi.fst)).add
    ((show ContDiffAt ℂ 2 (fun w : Space => w.1.2.2) v by fun_prop).mul (hi.fst.pow 2)))

private lemma eq_diff {L : Param × Pair → Pair} {v : Space}
    (h : ContDiffAt ℂ 2 L (diag v)) : ContDiffAt ℂ 1 (equations L) v := by
  have hi : ContDiffAt ℂ 1 (fun w => L (diag w)) v :=
    (h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp v (by unfold diag; fun_prop)
  have ha := amp_diff h
  have ha' : ContDiffAt ℂ 1 (amp L) v := ha.of_le (by norm_num)
  have hs : ContDiffAt ℂ 1 (slope L) v :=
    (ha.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  exact ((show ContDiffAt ℂ 1 (fun w : Space => w.1.1) v by fun_prop).prodMk
    (hi.fst.prodMk (ha'.sub contDiffAt_snd))).prodMk hs

private lemma amp_deriv {L : Param × Pair → Pair} {v : Space}
    (h : ContDiffAt ℂ 2 L (diag v)) :
    HasDerivAt (fun x => amp L (v.1, x)) (slope L v) v.2 := by
  have he : HasDerivAt (fun x : ℂ => (v.1, x)) ((0, 1) : Space) v.2 := by
    have hd := (hasDerivAt_id' v.2).smul_const ((0, 1) : Space)
    simpa [Prod.smul_mk] using hd.const_add ((v.1, 0) : Space)
  exact ((amp_diff h).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (f := fun x => (v.1, x)) _ he

private lemma eq_zero {q : ℝ} {L : Param × Pair → Pair}
    (hd : ContDiffOn ℂ 2 L (region q))
    (hz : ∀ b p, ((0, b), p) ∈ region q → L ((0, b), p) = p)
    (b : Pair) (x : ℂ) (h : diag ((0, b), x) ∈ region q) :
    equations L ((0, b), x) =
      ((0, x, x * H b x - x), 1 + 2 * b.1 * x + 3 * b.2 * x ^ 2) := by
  have he := amp_deriv (v := ((0, b), x)) (hd.contDiffAt ((region_open q).mem_nhds h))
  have hc : Continuous (fun z : ℂ => diag ((0, b), z)) := by unfold diag; fun_prop
  have hh : HasDerivAt (fun z => z * H b z) (slope L ((0, b), x)) x := by
    apply he.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt ((region_open q).mem_nhds h)] with z hzz
    exact congrArg (out b) (hz b (z, z) hzz).symm
  have hx := hasDerivAt_id' x
  have hy := hx.mul (((hx.const_mul b.1).const_add 1).add ((hx.pow 2).const_mul b.2))
  have hs : slope L ((0, b), x) = 1 + 2 * b.1 * x + 3 * b.2 * x ^ 2 := by
    rw [hh.unique hy]
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  unfold equations amp diag out
  rw [hs, hz b (x, x) h]

private lemma line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : E) : HasDerivAt (fun z : ℂ => x + z • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const y).const_add x

private lemma null_component {f : Space → Space} {y : Space}
    (hd : DifferentiableAt ℂ f center) (hy : fderiv ℂ f center y = 0)
    (g : Space → ℂ) (hg : Differentiable ℂ g) :
    HasDerivAt (fun z : ℂ => g (f (center + z • y))) 0 0 := by
  have hh := line_deriv center y
  have hd' : DifferentiableAt ℂ f (center + (0 : ℂ) • y) := by simpa
  have he := hd'.hasFDerivAt.comp_hasDerivAt (f := fun z : ℂ => center + z • y) 0 hh
  have ht := (hg _).hasFDerivAt.comp_hasDerivAt (f := f ∘ fun z : ℂ => center + z • y) 0 he
  simpa only [Function.comp_def, zero_smul, add_zero, hy, map_zero] using ht

private lemma eq_regular {q : ℝ} {L : Param × Pair → Pair}
    (hd : ContDiffOn ℂ 2 L (region q))
    (hz : ∀ b p, ((0, b), p) ∈ region q → L ((0, b), p) = p)
    (hc : diag center ∈ region q) :
    Function.Injective (fderiv ℂ (equations L) center) := by
  have he := (eq_diff (v := center) (hd.contDiffAt
    ((region_open q).mem_nhds hc))).differentiableAt (by norm_num)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨t, b, c⟩, x⟩ h
  have ht := null_component he h (fun v => v.1.1) (by fun_prop)
  have ht0 : t = 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const t).const_add 0).unique ht
  subst t
  have hh := null_component he h (fun v => v.1.2.1) (by fun_prop)
  have aux (a : ℂ) : ∀ᶠ z : ℂ in 𝓝 0,
      equations L (center + z • (((0, b, c), a) : Space)) =
        ((0, 1 + z * a, (1 + z * a) * H (1 + z * b, -1 + z * c) (1 + z * a) - (1 + z * a)),
          1 + 2 * (1 + z * b) * (1 + z * a) + 3 * (-1 + z * c) * (1 + z * a) ^ 2) := by
    have ht' : Tendsto (fun z : ℂ => diag (center + z • (((0, b, c), a) : Space)))
        (𝓝 0) (𝓝 (diag center)) := by
      simpa using (show Continuous (fun z : ℂ => diag (center + z • (((0, b, c), a) : Space)))
        by unfold diag; fun_prop).continuousAt (x := 0) |>.tendsto
    filter_upwards [ht'.eventually ((region_open q).mem_nhds hc)] with z hz'
    simp only [center, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero] at hz' ⊢
    exact eq_zero hd hz _ _ hz'
  have hx : HasDerivAt (fun z => 1 + z * x) 0 (0 : ℂ) := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [aux x] with z hz'
    rw [hz']
  have hx0 : x = 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const x).const_add 1).unique hx
  subst x
  have h1 : HasDerivAt (fun z => z * (b + c)) 0 (0 : ℂ) := by
    apply (null_component he h (fun v => v.1.2.2) (by fun_prop)).congr_of_eventuallyEq
    filter_upwards [aux 0] with z hz'
    rw [hz']
    dsimp [H]
    ring
  have h2 : HasDerivAt (fun z => z * (2 * b + 3 * c)) 0 (0 : ℂ) := by
    apply (null_component he h (fun v => v.2) (by fun_prop)).congr_of_eventuallyEq
    filter_upwards [aux 0] with z hz'
    rw [hz']
    dsimp
    ring
  have hb : b + c = 0 := by simpa using ((hasDerivAt_id' _).mul_const _).unique h1
  have hc' : 2 * b + 3 * c = 0 := by simpa using ((hasDerivAt_id' _).mul_const _).unique h2
  have hbc : c = 0 := by linear_combination hc' - 2 * hb
  simp [hbc] at hb
  subst b
  subst c
  rfl

private lemma tune {q : ℝ} {L : Param × Pair → Pair} (hq : 0 < q)
    (hd : ContDiffOn ℂ 2 L (region q))
    (hz : ∀ b p, ((0, b), p) ∈ region q → L ((0, b), p) = p) :
    ∃ (a : ℝ) (u : Param) (x : ℂ), 0 < a ∧ a < 1 ∧ ‖u.1‖ = a ^ 4 ∧
      (u, x, x) ∈ region q ∧ (L (u, x, x)).1 = 1 ∧
      amp L (u, x) = x ∧ slope L (u, x) = 0 := by
  have hc : diag center ∈ region q := by
    norm_num [region, diag, center, Prod.norm_def, hq]
  have he := eq_diff (v := center) (hd.contDiffAt ((region_open q).mem_nhds hc))
  have hm := (he.hasStrictFDerivAt (he.differentiableAt (by norm_num)).hasFDerivAt
    (by norm_num)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr
      (LinearMap.surjective_of_injective (f := (fderiv ℂ (equations L) center).toLinearMap)
        (eq_regular hd hz hc)))
  have ho : equations L '' (diag ⁻¹' region q) ∈ 𝓝 (equations L center) := by
    rw [← hm]
    exact image_mem_map ((show Continuous diag by unfold diag; fun_prop).continuousAt
      ((region_open q).mem_nhds hc))
  have hc' : equations L center = ((0, 1, 0), 0) := by
    unfold center
    rw [eq_zero hd hz _ _ hc]
    norm_num [H]
  have ht : Tendsto (fun a : ℝ => (((a : ℂ) ^ 4, 1, 0), 0) : ℝ → Space)
      (𝓝[>] 0) (𝓝 (equations L center)) := by
    rw [hc']
    simpa using (show Continuous (fun a : ℝ => (((a : ℂ) ^ 4, 1, 0), 0) : ℝ → Space)
      by fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨a, ⟨⟨u, x⟩, hx, h⟩, ha, ha'⟩ := ((ht.eventually ho).and
    (Eventually.and (self_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioi 0)
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))))).exists
  change 0 < a at ha
  simp only [equations, Prod.mk.injEq, sub_eq_zero] at h
  exact ⟨a, u, x, ha, ha', by rw [h.1.1, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha], hx, h.1.2.1, h.1.2.2, h.2⟩

private lemma quadratic {f : ℂ → ℂ} {x : ℂ} (hd : ContDiffAt ℂ 2 f x)
    (hz : HasDerivAt f 0 x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ K * dist y x ^ 2 := by
  have hd' : ContDiffAt ℂ 1 (fun y => fderiv ℂ f y 1) x :=
    (hd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  obtain ⟨K, s, hs, hk⟩ := hd'.exists_lipschitzOnWith
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    ((hd.eventually (by norm_num)).and (eventually_mem_set.mpr hs))
  refine ⟨K, K.coe_nonneg, ?_⟩
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hm (z : ℂ) (hz' : z ∈ closedBall x (dist y x)) := hr'
    ((mem_closedBall.mp hz').trans_lt (mem_ball.mp hy))
  rw [sq, ← mul_assoc, dist_eq_norm, dist_eq_norm y x]
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z h => (hm z h).1.differentiableAt (by norm_num)) ?_
    (convex_closedBall x (dist y x)) (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  intro z h
  have hh : dist (deriv f z) (deriv f x) ≤ K * dist z x :=
    hk.dist_le_mul _ (hm z h).2 _ (mem_of_mem_nhds hs)
  rw [hz.deriv, dist_zero_right] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((mem_closedBall.mp h).trans_eq (dist_eq_norm _ _)) K.coe_nonneg)

-- Along the diagonal we allow error r. Across it we require the smaller error r²,
-- since the derivative cancellation only controls displacements along the diagonal.
private def tube (x : ℂ) (r : ℝ) : Set Pair :=
  {p | dist p (x, x) ≤ r ∧ dist p.2 p.1 ≤ r ^ 2}

private def exitPt (u : Param) (n : ℕ) (p : Pair) := block n u (u.1 ^ n) p

private def good (u : Param) (x : ℂ) (K r : ℝ) (z : Pair) : Prop :=
  ‖z‖ ≤ K ∧ ‖1 - z.1‖ ≤ K * r ∧ dist (out u.2 z) x ≤ K * r ^ 2

private lemma estimates {q C : ℝ} {L : Param × Pair → Pair} {u : Param} {x : ℂ}
    (hd : ContDiffOn ℂ 2 L (region q)) (h : (u, x, x) ∈ region q)
    (hb : ∀ p, (u, p) ∈ region q → ∀ n : ℕ, 0 < n →
        dist (exitPt u n p) (L (u, p)) ≤ C * ‖u.1‖ ^ n)
    (he : (L (u, x, x)).1 = 1) (ha : amp L (u, x) = x) (hs : slope L (u, x) = 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r in 𝓝 (0 : ℝ), ∀ n : ℕ, 0 < n → C * ‖u.1‖ ^ n ≤ r ^ 2 →
      ∀ p ∈ tube x r, good u x K r (exitPt u n p) := by
  let F (p : Pair) := L (u, p)
  have hl := hd.contDiffAt ((region_open q).mem_nhds h)
  have hf : ContDiffAt ℂ 1 F (x, x) :=
    (hl.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp _ (by fun_prop)
  have ham : ContDiffAt ℂ 2 (fun z => amp L (u, z)) x :=
    (amp_diff (v := (u, x)) hl).comp x (by fun_prop)
  have hder := amp_deriv (v := (u, x)) hl
  rw [hs] at hder
  obtain ⟨A, hA, he'⟩ := quadratic ham hder
  obtain ⟨B, S, hS, hB⟩ := hf.exists_lipschitzOnWith
  obtain ⟨D, T, hT, hD⟩ := (show ContDiffAt ℂ 1 (out u.2) (F (x, x))
    by unfold out H; fun_prop).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp hT
  have hop : ∀ᶠ p in 𝓝 (x, x), (u, p) ∈ region q :=
    (show Continuous (fun p : Pair => (u, p)) by fun_prop).continuousAt
      ((region_open q).mem_nhds h)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.mp
    (hop.and (Eventually.and (eventually_mem_set.mpr hS) (hf.continuousAt.eventually
      (eventually_mem_set.mpr hT))))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp he'
  let K := max (1 + (B : ℝ) + ‖F (x, x)‖) (D * (1 + (B : ℝ)) + A)
  have hk : 1 + (B : ℝ) + ‖F (x, x)‖ ≤ K := le_max_left _ _
  have hk' : 1 + (B : ℝ) ≤ K := by linarith [norm_nonneg (F (x, x))]
  refine ⟨K, by linarith [B.coe_nonneg], ?_⟩
  have small : ∀ᶠ r in 𝓝 (0 : ℝ), (1 + (B : ℝ)) * r < δ :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [small, gt_mem_nhds hρ, gt_mem_nhds hη, gt_mem_nhds zero_lt_one]
    with r hr h1 h2 h3 n hn herr p hp
  let z := exitPt u n p
  have hp' := hp.1
  have hr0 := dist_nonneg.trans hp'
  have hp1 : dist p.1 x ≤ r := le_trans (le_max_left _ _) hp'
  have hp2 : dist (p.1, p.1) (x, x) ≤ r := max_le hp1 hp1
  obtain ⟨hu, hpS, -⟩ := hρ' (hp'.trans_lt h1)
  obtain ⟨-, hpS', hpT⟩ := hρ' (hp2.trans_lt h1)
  have hnear : dist z (F p) ≤ r ^ 2 := (hb p hu n hn).trans herr
  have hcenter : dist z (F (x, x)) ≤ (1 + (B : ℝ)) * r := by
    apply (dist_triangle _ (F p) _).trans
    have ht := (hB.dist_le_mul p hpS _ (mem_of_mem_nhds hS)).trans
      (mul_le_mul_of_nonneg_left hp' B.coe_nonneg)
    nlinarith
  have hdiff : dist z (F (p.1, p.1)) ≤ (1 + (B : ℝ)) * r ^ 2 := by
    have hpp : dist p (p.1, p.1) ≤ r ^ 2 := max_le
      (by rw [dist_self]; positivity) hp.2
    apply (dist_triangle _ (F p) _).trans
    rw [add_mul, one_mul]
    exact add_le_add hnear ((hB.dist_le_mul _ hpS _ hpS').trans
      (mul_le_mul_of_nonneg_left hpp B.coe_nonneg))
  refine ⟨?_, ?_, ?_⟩
  · have ht := norm_sub_norm_le z (F (x, x))
    rw [← dist_eq_norm] at ht
    change ‖z‖ ≤ K
    nlinarith [B.coe_nonneg]
  · rw [← dist_eq_norm, dist_comm, ← he]
    exact (le_max_left _ _).trans (hcenter.trans (mul_le_mul_of_nonneg_right hk' hr0))
  · have ht := (hD.dist_le_mul z (hδ' (mem_ball.mpr (hcenter.trans_lt hr))) _ hpT).trans
      (mul_le_mul_of_nonneg_left hdiff D.coe_nonneg)
    have ht' := (hη' (hp1.trans_lt h2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hp1 2) hA)
    rw [ha] at ht'
    apply (dist_triangle _ (out u.2 (F (p.1, p.1))) _).trans
    apply (add_le_add ht ht').trans
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

-- The extra iterate, expressed at the next entry scale. Here s = t^(2n).
private def reset (u : Param) (s : ℂ) (z : Pair) : Pair :=
  (z.1 * (1 - z.1) ^ 16 / (u.1 ^ 2 * s) + out u.2 z * (1 - (1 - z.1) ^ 8),
    out u.2 z + z.2 * (s * z.2) ^ 16)

private lemma reset_bound {u : Param} {x : ℂ} {K : ℝ} (hk : 1 ≤ K) :
    ∃ D : ℝ, ∀ (r y : ℝ) (s : ℂ) (z : Pair), 0 ≤ r → r ≤ y → y ≤ 1 →
      ‖s‖ = y ^ 8 → good u x K r z →
      dist (reset u s z) (out u.2 z, out u.2 z) ≤ D * y ^ 8 := by
  have hk0 : 0 < K := by linarith
  refine ⟨max (K * K ^ 16 / ‖u.1‖ ^ 2 + (K + ‖x‖) * K ^ 8) (K * K ^ 16), ?_⟩
  rintro r y s z hr hry hy hs ⟨hz, hz1, hz2⟩
  have hy0 := hr.trans hry
  have h1 : ‖z.1‖ ≤ K := (le_max_left _ _).trans hz
  have h2 : ‖z.2‖ ≤ K := (le_max_right _ _).trans hz
  have ho : ‖out u.2 z‖ ≤ K + ‖x‖ := by
    have ht := norm_sub_norm_le (out u.2 z) x
    rw [← dist_eq_norm] at ht
    linarith [mul_le_of_le_one_right hk0.le (pow_le_one₀ hr (hry.trans hy) (n := 2))]
  have hu := hz1.trans (mul_le_mul_of_nonneg_left hry hk0.le)
  rw [Prod.dist_eq, max_mul_of_nonneg _ _ (by positivity : 0 ≤ y ^ 8)]
  apply max_le_max
  · change dist (z.1 * (1 - z.1) ^ 16 / (u.1 ^ 2 * s) + out u.2 z * (1 - (1 - z.1) ^ 8))
      (out u.2 z) ≤ _
    rw [dist_eq_norm, add_sub_assoc, mul_one_sub, sub_sub_cancel_left, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_mul, norm_pow, norm_mul, norm_pow, hs]
      apply (div_le_div_of_nonneg_right (mul_le_mul h1
        (pow_le_pow_left₀ (norm_nonneg _) hu 16) (by positivity) hk0.le) (by positivity)).trans
      by_cases h : y = 0
      · simp [h]
      rw [mul_pow, show y ^ 16 = y ^ 8 * y ^ 8 by ring, ← mul_assoc, ← mul_assoc,
        mul_div_mul_right _ _ (pow_ne_zero _ h), div_mul_eq_mul_div]
    · rw [norm_neg, norm_mul, norm_pow, mul_assoc (K + ‖x‖), ← mul_pow]
      exact mul_le_mul ho (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity) (by positivity)
  · change dist (out u.2 z + z.2 * (s * z.2) ^ 16) (out u.2 z) ≤ _
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_mul, hs, mul_pow,
      mul_comm ((y ^ 8) ^ 16), mul_assoc K]
    exact mul_le_mul h2 (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 _)
      (pow_le_of_le_one (by positivity) (pow_le_one₀ hy0 hy) (by decide : 16 ≠ 0))
      (by positivity) (by positivity)) (by positivity) hk0.le

private lemma tube_next {u : Param} {s x : ℂ} {z : Pair} {K r : ℝ} (hk : 1 ≤ K)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hg : good u x K r z)
    (he : dist (reset u s z) (out u.2 z, out u.2 z) ≤ r ^ 4 / 2) :
    reset u s z ∈ tube x ((K + 1) * r ^ 2) := by
  have h4 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr hr1 (by decide)
  constructor
  · apply (dist_triangle _ (out u.2 z, out u.2 z) _).trans
    rw [Prod.dist_eq (x := (out u.2 z, out u.2 z)), max_self]
    linarith [hg.2.2, sq_nonneg r]
  · apply (dist_triangle_right _ _ (out u.2 z)).trans
    rw [Prod.dist_eq, max_le_iff] at he
    apply (add_le_add he.2 he.1).trans
    rw [add_halves, mul_pow, ← pow_mul]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))

private def scale (r s : ℂ) (p : Pair) : Pair := (r * p.1, s * p.2)

private lemma scale_step {u : Param} (ht : u.1 ≠ 0) (n : ℕ) (s : ℂ) (p : Pair) :
    poly u (scale (u.1 ^ (n + 1)) s p) =
      scale (u.1 ^ n) (u.1 * s) (step u (u.1 ^ (n + 1)) s p) := by
  unfold poly scale step out
  dsimp only
  rw [← G_eq, pow_succ]
  ext1
  · dsimp only
    field_simp
  · dsimp only
    ring

private lemma scale_block {u : Param} (ht : u.1 ≠ 0) (n : ℕ) (s : ℂ) (p : Pair) :
    (poly u)^[n] (scale (u.1 ^ n) s p) = scale 1 (u.1 ^ n * s) (block n u s p) := by
  induction n generalizing s p with
  | zero => simp [block]
  | succ n ih =>
    rw [Function.iterate_succ_apply, scale_step ht, ih, block, pow_succ _ n, mul_assoc]

private lemma scale_exit {u : Param} (ht : u.1 ≠ 0) (n : ℕ) (p : Pair) :
    (poly u)^[n] (u.1 ^ n • p) = scale 1 (u.1 ^ (2 * n)) (exitPt u n p) := by
  rw [two_mul, pow_add]
  exact scale_block ht n _ p

private lemma scale_return {u : Param} (ht : u.1 ≠ 0) (n : ℕ) (p : Pair) :
    (poly u)^[n + 1] (u.1 ^ n • p) =
      u.1 ^ (2 * n + 1) • reset u (u.1 ^ (2 * n)) (exitPt u n p) := by
  rw [Function.iterate_succ_apply', scale_exit ht, pow_succ _ (2 * n)]
  generalize exitPt u n p = z
  have hn := pow_ne_zero (2 * n) ht
  ext1 <;> simp only [poly, scale, reset, out, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, one_mul]
  · field_simp
  · ring

-- Put |t| = a⁴ and rₙ = e * aⁿ. Choosing e = a / (K + 1) gives
-- r₂ₙ₊₁ = (K + 1) * rₙ². The transverse return error is bounded by D * a^(8n).
private lemma parameters :
    ∃ (u : Param) (x : ℂ) (K : ℝ) (r : ℕ → ℝ), u.1 ≠ 0 ∧ ‖u.1‖ < 1 ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ p ∈ tube x (r n),
        good u x K (r n) (exitPt u n p) ∧
        reset u (u.1 ^ (2 * n)) (exitPt u n p) ∈ tube x (r (2 * n + 1)) := by
  obtain ⟨q, C, L, hq, hq', _, hd, hz, hb⟩ := limit_block
  obtain ⟨a, u, x, ha, ha', hu, h, he, ham, hs⟩ := tune hq hd hz
  obtain ⟨K, hk, hest⟩ := estimates hd h (hb u) he ham hs
  obtain ⟨D, hD⟩ := reset_bound (u := u) (x := x) hk
  have hk' : 0 < K + 1 := by linarith
  let e := a / (K + 1)
  have he0 : 0 < e := by unfold e; positivity
  have he1 : e ≤ 1 := (div_le_iff₀ hk').mpr (by linarith)
  let r (n : ℕ) := e * a ^ n
  have hy := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha'
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using hy.const_mul e
  have hr0 (n) : 0 < r n := by unfold r; positivity
  have ht : u.1 ≠ 0 := norm_pos_iff.mp (by rw [hu]; positivity)
  have ht1 : ‖u.1‖ < 1 := h.1.trans (by linarith)
  refine ⟨u, x, K, r, ht, ht1, hr0, hr, ?_⟩
  have hC : ∀ᶠ n in atTop, C * (a ^ n) ^ 2 < e ^ 2 := by
    have hl := (hy.pow 2).const_mul C
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hl
    exact hl.eventually (gt_mem_nhds (by positivity))
  have hD' : ∀ᶠ n in atTop, D * (a ^ n) ^ 4 < e ^ 4 / 2 := by
    have hl := (hy.pow 4).const_mul D
    simp only [zero_pow (by decide : 4 ≠ 0), mul_zero] at hl
    exact hl.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hr.eventually hest, hC, hD', eventually_gt_atTop 0]
    with n hn hc hd' hn' p hp
  have hpow : C * ‖u.1‖ ^ n ≤ r n ^ 2 := by
    rw [hu, pow_right_comm, show (a ^ n) ^ 4 = (a ^ n) ^ 2 * (a ^ n) ^ 2 by ring,
      ← mul_assoc, show r n = e * a ^ n from rfl, mul_pow]
    exact mul_le_mul_of_nonneg_right hc.le (by positivity)
  have hg := hn n hn' hpow p hp
  have hnext : r (2 * n + 1) = (K + 1) * r n ^ 2 := by
    unfold r e
    rw [pow_succ, pow_mul', mul_pow]
    field_simp
  have hry : r n ≤ a ^ n := mul_le_of_le_one_left (by positivity) he1
  have hy1 : a ^ n ≤ 1 := pow_le_one₀ ha.le ha'.le
  refine ⟨hg, ?_⟩
  rw [hnext]
  apply tube_next hk (hr0 n).le (hry.trans hy1) hg
  have hn'' : ‖u.1 ^ (2 * n)‖ = (a ^ n) ^ 8 := by
    rw [norm_pow, hu, ← pow_mul, ← pow_mul]
    congr 1
    ring
  apply (hD _ _ _ _ (hr0 n).le hry hy1 hn'' hg).trans
  calc
    D * (a ^ n) ^ 8 = D * (a ^ n) ^ 4 * (a ^ n) ^ 4 := by ring
    _ ≤ e ^ 4 / 2 * (a ^ n) ^ 4 := mul_le_mul_of_nonneg_right hd'.le (by positivity)
    _ = r n ^ 4 / 2 := by unfold r; ring

-- The entry time of block j is its length minus the initial length. Sampling
-- just before the extra iterate gives a common limit throughout the open set.
private lemma open_orbits :
    ∃ (u : Param) (U : Set Pair) (s : ℕ → ℕ), u.1 ≠ 0 ∧ IsOpen U ∧ U.Nonempty ∧
      Tendsto s atTop atTop ∧ ∀ p ∈ U, Tendsto (fun j => (poly u)^[s j] p) atTop (𝓝 (1, 0)) := by
  obtain ⟨u, x, K, r, ht, ht', hr, hr', he⟩ := parameters
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let n : ℕ → ℕ := Nat.rec N (fun _ k => 2 * k + 1)
  have ns (j : ℕ) : n (j + 1) = 2 * n j + 1 := rfl
  have nm : StrictMono n := strictMono_nat_of_lt_succ fun i => by rw [ns]; omega
  have nb (j : ℕ) : N ≤ n j := nm.monotone (Nat.zero_le j)
  let s (j : ℕ) := n j + (n j - N)
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right _ _) nm.tendsto_atTop
  let U := {p : Pair | dist p (x, x) < r N ∧ dist p.2 p.1 < (r N) ^ 2}
  have ho : IsOpen U := by
    exact (isOpen_lt (show Continuous (fun p : Pair => dist p (x, x)) by fun_prop)
      continuous_const).inter
      (isOpen_lt (show Continuous (fun p : Pair => dist p.2 p.1) by fun_prop) continuous_const)
  have hu : (x, x) ∈ U := by
    simp [U, hr N, pow_pos (hr N)]
  let f (p : Pair) := (u.1 ^ N)⁻¹ • p
  have hne : (f ⁻¹' U).Nonempty :=
    ⟨u.1 ^ N • (x, x), by simpa only [mem_preimage, f, inv_smul_smul₀ (pow_ne_zero N ht)] using hu⟩
  refine ⟨u, f ⁻¹' U, s, ht, ho.preimage (by unfold f; fun_prop), hne, hs, ?_⟩
  intro p hp
  have entry (j : ℕ) : ∃ v ∈ tube x (r (n j)),
      (poly u)^[n j - N] p = u.1 ^ (n j) • v := by
    induction j with
    | zero =>
      refine ⟨f p, ⟨hp.1.le, hp.2.le⟩, ?_⟩
      simp [show n 0 = N from rfl, f, smul_inv_smul₀ (pow_ne_zero N ht)]
    | succ j ih =>
      obtain ⟨v, hv, hv'⟩ := ih
      rw [ns]
      refine ⟨_, (hN _ (nb j) v hv).2, ?_⟩
      rw [show 2 * n j + 1 - N = n j + 1 + (n j - N) by have := nb j; omega,
        Function.iterate_add_apply, hv', scale_return ht]
  have hlim : Tendsto (fun j => max (K * r (n j)) (‖u.1‖ ^ (2 * n j) * K)) atTop (𝓝 0) := by
    have h1 := (hr'.comp nm.tendsto_atTop).const_mul K
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht').comp
      (show Tendsto (fun j => 2 * n j) atTop atTop from
        tendsto_atTop_mono (fun j => by omega) nm.tendsto_atTop)).mul_const K
    simpa [Function.comp_def] using h1.max h2
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hlim
  intro j
  obtain ⟨v, hv, hv'⟩ := entry j
  obtain ⟨hz, hz', -⟩ := (hN _ (nb j) v hv).1
  dsimp only [s]
  rw [Function.iterate_add_apply, hv', scale_exit ht, Prod.dist_eq]
  apply max_le_max
  · simpa [scale, dist_eq_norm, norm_sub_rev] using hz'
  · simp only [scale, dist_zero_right, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hz) (by positivity)

private lemma no_period (u : Param) (n : ℕ) (hn : 0 < n) :
    (poly u)^[n] (1, 0) ≠ (1, 0) := by
  have h0 : poly u 0 = 0 := by ext1 <;> simp [poly, out]
  have h1 : poly u (1, 0) = 0 := by ext1 <;> simp [poly, out]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Function.iterate_succ_apply, h1, Function.iterate_fixed h0]
  exact fun h => zero_ne_one (congrArg Prod.fst h : (0 : ℂ) = 1)

open MvPolynomial

-- The two leading terms on the line at infinity are nonzero multiples
-- of the seventeenth powers of the two affine coordinates.
private def homH (b : Pair) : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 2 + C b.1 * (X 1 * X 0) + C b.2 * X 1 ^ 2

private def polys (u : Param) : Lift 2 :=
  ![X 0 ^ 17,
    C u.1⁻¹ * (X 1 * (X 0 - X 1) ^ 16) +
      C u.1 * (X 2 * homH u.2 * (X 0 ^ 8 - (X 0 - X 1) ^ 8) * X 0 ^ 6),
    C u.1 * (X 2 * (homH u.2 * X 0 ^ 14 + X 2 ^ 16))]

private lemma polys_spec {u : Param} (ht : u.1 ≠ 0) :
    IsHolomorphicSelfMapLift (polys u) 17 := by
  constructor
  · intro i
    have h (i : Fin 3) := isHomogeneous_X ℂ i
    have hh : (homH u.2).IsHomogeneous 2 :=
      (((h 0).pow 2).add (((h 1).mul (h 0)).C_mul u.2.1)).add (((h 1).pow 2).C_mul u.2.2)
    have hd := (h 0).sub (h 1)
    fin_cases i
    · exact (h 0).pow 17
    · exact (((h 1).mul (hd.pow 16)).C_mul u.1⁻¹).add
        (((((h 2).mul hh).mul (((h 0).pow 8).sub (hd.pow 8))).mul ((h 0).pow 6)).C_mul u.1)
    · exact ((h 2).mul ((hh.mul ((h 0).pow 14)).add ((h 2).pow 16))).C_mul u.1
  · intro x hx
    have h0 : x 0 = 0 := by simpa [liftMap, polys] using congrFun hx 0
    have h1 : x 1 = 0 := by simpa [liftMap, polys, h0, ht] using congrFun hx 1
    have h2 : x 2 = 0 := by simpa [liftMap, polys, h0, ht] using congrFun hx 2
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private def embed (p : ℂ × ℂ) : V 2 := ![1, p.1, p.2]

private lemma embed_cont : Continuous embed := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_fst
  · exact continuous_snd

private def project (x : V 2) : ℂ × ℂ := (chart x 1, chart x 2)

private lemma embed_project {x : V 2} (hx : x 0 ≠ 0) : embed (project x) = chart x := by
  funext i
  fin_cases i
  · exact (chart_zero hx).symm
  · rfl
  · rfl

private lemma embed_iterate (u : Param) (n : ℕ) (p : ℂ × ℂ) :
    (liftMap (polys u))^[n] (embed p) = embed ((poly u)^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' (poly u)]
    funext i
    fin_cases i <;> simp [liftMap, embed, polys, homH, poly, out, H, mul_assoc]

private lemma affine_iterate {u : Param} (ht : u.1 ≠ 0) (n : ℕ) {x : V 2}
    (hx : x 0 ≠ 0) :
    affine (polys u) n x = embed ((poly u)^[n] (project x)) := by
  rw [← affine_smul (polys_spec ht) (inv_ne_zero hx) n x]
  change affine _ _ (chart x) = _
  rw [← embed_project hx, affine, embed_iterate]
  simp [chart, embed]

private lemma affine_ne {u : Param} (ht : u.1 ≠ 0) (n : ℕ) {x : V 2} (hx : x 0 ≠ 0) :
    (liftMap (polys u))^[n] x 0 ≠ 0 := by
  have h := congrFun (affine_iterate ht n hx) 0
  intro he
  simp [affine, chart, he, embed] at h

private lemma escape_radius (hP : IsHolomorphicSelfMapLift P 17) :
    ∃ R : ℝ, ∀ x : V k, R < ‖x‖ → ‖x‖ ≤ ‖liftMap P x‖ := by
  have he : (sphere (0 : V k) 1).Nonempty := by
    exact ⟨1, by simp⟩
  obtain ⟨y, hy, hm⟩ := (isCompact_sphere _ _).exists_isMinOn he
    (lift_diff P).continuous.norm.continuousOn
  have hy0 : y ≠ 0 := by
    intro h
    simp [h] at hy
  have hp : 0 < ‖liftMap P y‖ := norm_pos_iff.mpr fun h => hy0 (hP.2 y h)
  refine ⟨max 1 (1 / ‖liftMap P y‖), ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hx
  have hx' : 0 < ‖x‖ := zero_lt_one.trans h1
  let c : ℂ := (‖x‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  have hs : c • x ∈ sphere (0 : V k) 1 := by
    simp [norm_smul, hc, hx'.ne']
  have h : ‖liftMap P y‖ ≤ ‖liftMap P (c • x)‖ := hm hs
  have hsm : liftMap P (c • x) = (c ^ 17) • liftMap P x :=
    funext fun i => (hP.1 i).eval_smul c x
  rw [hsm, norm_smul, norm_pow, hc, inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)] at h
  calc
    ‖x‖ ≤ ‖x‖ * ‖x‖ ^ 15 := le_mul_of_one_le_right hx'.le (one_le_pow₀ h1.le)
    _ ≤ (‖x‖ * ‖liftMap P y‖) * (‖x‖ * ‖x‖ ^ 15) :=
      le_mul_of_one_le_left (by positivity) ((div_lt_iff₀ hp).mp h2).le
    _ = ‖liftMap P y‖ * ‖x‖ ^ 17 := by ring
    _ ≤ _ := h

private lemma bound_of_limit {u : Param} {s : ℕ → ℕ} {q : ℂ × ℂ} (ht : u.1 ≠ 0)
    (hs : Tendsto s atTop atTop) :
    ∃ B : ℝ, ∀ p, Tendsto (fun j => (poly u)^[s j] p) atTop (𝓝 q) →
      ∀ n : ℕ, ‖embed ((poly u)^[n] p)‖ ≤ B := by
  obtain ⟨R, hR⟩ := escape_radius (polys_spec ht)
  refine ⟨max R (‖embed q‖ + 1), ?_⟩
  intro p hp n
  have h := (embed_cont.continuousAt.tendsto.comp hp).norm
  obtain ⟨j, hj, hb⟩ := ((hs.eventually (eventually_ge_atTop n)).and
    (h.eventually_le_const (lt_add_one ‖embed q‖))).exists
  by_contra! hbad
  have hlarge : ∀ m ≥ n, max R (‖embed q‖ + 1) < ‖embed ((poly u)^[m] p)‖ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hbad
    | succ m hm ih =>
      apply ih.trans_le
      rw [← embed_iterate, ← embed_iterate, Function.iterate_succ_apply']
      apply hR
      rw [embed_iterate]
      exact (max_lt_iff.mp ih).1
  exact (max_lt_iff.mp (hlarge (s j) hj)).2.not_ge hb

/--
Resolved true: Astorg, Buff, Dujardin, Peters and Raissy construct polynomial skew products of ℂ²
that extend to holomorphic endomorphisms of ℙ² with a wandering Fatou component. Source: G. Buzzard,
J. E. Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several Complex Variables Problem List,
arXiv:math/9509202 (1995), Problem 70; resolution: M. Astorg, X. Buff, R. Dujardin, H. Peters, J.
Raissy, A two-dimensional polynomial mapping with a wandering Fatou component, Ann. of Math. 184
(2016), 263-313, arXiv:1411.1188, Main Theorem (an endomorphism of ℙ²(ℂ) induced by a polynomial
skew-product ℂ² → ℂ² possesses a wandering Fatou component, with bounded orbits), the Fatou set
being defined in §1 as the largest open subset of ℙᵏ(ℂ) where the iterates are locally
equicontinuous; P. Berger, S. Biebler, arXiv:2001.08649, §1.1, record it as answering the question
of Fornæss and Sibony, https://arxiv.org/abs/1411.1188.
-/
public theorem existsWanderingFatouComponent_holds : existsWanderingFatouComponent
    := by
  obtain ⟨u, U, s, ht, ho, hu, hs, hl⟩ := open_orbits
  let W := {x : V 2 | x 0 ≠ 0 ∧ project x ∈ U}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h : ContinuousAt project x :=
      (((continuous_apply 1).continuousAt.comp (chart_cont hx.1)).prodMk_nhds
        ((continuous_apply 2).continuousAt.comp (chart_cont hx.1)))
    exact inter_mem ((continuous_apply 0).continuousAt.eventually_ne hx.1)
      (h (ho.mem_nhds hx.2))
  obtain ⟨p, hp⟩ := hu
  have hw' : W.Nonempty := by
    refine ⟨embed p, one_ne_zero, ?_⟩
    simpa [project, chart, embed] using hp
  obtain ⟨B, hb⟩ := bound_of_limit (q := (1, 0)) ht hs
  refine wandering_of_bounded_orbits (by decide : 2 ≤ 17) (polys_spec ht)
    hw hw' (B := B) ?_ hs (a := embed (1, 0)) rfl ?_ ?_
  · intro x hx n
    refine ⟨affine_ne ht n hx.1, ?_⟩
    change ‖affine (polys u) n x‖ ≤ B
    rw [affine_iterate ht n hx.1]
    exact hb _ (hl _ hx.2) n
  · intro x hx
    change Tendsto (fun j => affine (polys u) (s j) x) atTop _
    simp_rw [affine_iterate ht _ hx.1]
    exact embed_cont.continuousAt.tendsto.comp (hl _ hx.2)
  · intro n hn'
    rw [embed_iterate]
    refine ⟨one_ne_zero, ?_⟩
    change chart (embed _) ≠ _
    have he (z : ℂ × ℂ) : chart (embed z) = embed z := by simp [chart, embed]
    rw [he]
    intro h
    exact no_period u n hn' (Prod.ext (congrFun h 1) (congrFun h 2))

end
end MathlibExt.Dynamics.WanderingFatouComponentProjectiveSpaceAMR119Problem0067Wanted
