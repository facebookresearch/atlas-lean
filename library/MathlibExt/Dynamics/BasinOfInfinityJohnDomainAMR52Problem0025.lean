/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.KoebeQuarter
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.Analysis.Complex.NormalFamilies

@[expose] public section

set_option linter.style.longLine false in
/-!
# Basins of infinity that are John domains

For a complex polynomial `P` of degree at least two, the basin of infinity of `P` is a John domain
with center `∞` if and only if `P` has no parabolic periodic point and no critical point in its
Julia set is recurrent.

## Main definitions

* `MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted.basinOfInfinity`: the points
  whose orbit tends to `∞`.
* `MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted.juliaSet`: the boundary of
  the basin of infinity.
* `MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted.IsJohnDomainAtInfinity`: the
  John condition with center `∞`, stated with injective arcs to `∞`.
* `MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted.HasParabolicCycle`: the
  existence of a periodic point whose multiplier is a root of unity.
* `MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted.CriticalPointsInJuliaNonrecurrent`:
  no critical point in the Julia set lies in the closure of its positive iterates at times `n ≥ 1`
  (note: the inherited frozen docstrings write `ω(c)` for this positive-orbit closure, which
  differs in general from the usual ω-limit set, e.g. for `0` under `z² - 2`, while encoding the
  intended nonrecurrence predicate).
* `MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted.basinJohnIffSemiHyperbolic`:
  the equivalence, for every complex polynomial of degree at least two.

## Main results

* `MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted.basinJohnIffSemiHyperbolic_holds`:
  the equivalence holds.

## Proof outline

Let `J` be the Julia set, `d` the degree of `P`, `G` the Green function of the basin of infinity,
so that `G ∘ P = d G`, and `M(x, s)` the maximum of `G` on the closed disc of center `x` and radius
`s`. Both sides of the equivalence are shown to be equivalent to a doubling property: there is a
constant `C` with `M(x, s) ≤ C M(x, s / 2)` for all `x ∈ J` and `0 < s ≤ 1`.

* *John implies doubling.* On a John arc from `z`, a point at distance `r` from `z` is at distance
  at least `ε r` from `J`, so Harnack's inequality compares `G z` with values of `G` at points that
  are far from `J` relative to the scale. Maximising `G(z) (2 s - |z - x|) ^ m` on the disc of
  radius `2 s` bounds `M(x, s)` by a multiple of such a value. If too many consecutive scales
  `2 ^ k s` were not doubling, moving these points to the largest scale would give too many points
  that are far from each other in one disc. So one of boundedly many consecutive scales is
  doubling, and Montel's theorem for rescaled iterates carries this over to every scale.
* *Doubling excludes parabolic cycles.* Let an iterate `g = P ^ N` fix `z` with derivative one. If
  `z ∉ J`, a limit `ψ` of the means of the iterates of `g` satisfies `ψ ∘ g = ψ` and `ψ' z = 1`, so
  `g` is the identity, which is impossible. If `z ∈ J`, then `g ^ l` maps the disc of radius `s / 2`
  about `z` into that of radius `s` for small `s`, so `d ^ (N l) M(z, s / 2) ≤ M(z, s)` for every
  `l`.
* *Doubling excludes recurrent critical points in `J`.* A normalised rescaled iterate at a
  recurrent critical point `c`, composed with a return map to `c`, agrees with its value at `0` to
  twice the order there, up to a small error. Repeating this contradicts the doubling property,
  which keeps normalised rescaled iterates away from constants.
* *Doubling implies John.* A point `z` of the basin in a fixed disc has a point within half its
  distance to `J` at which `G` is larger by a definite factor. Along the resulting chain `G` grows
  geometrically, but at most polynomially in the distance travelled, so the distance to `J` doubles
  within a bounded number of steps. The polygonal path so obtained, continued along a ray, satisfies
  the John condition, and removing its loops makes it injective.
* *Semi-hyperbolicity implies doubling.* The components of the preimages of a disc under iterates of
  `P` have charts from the unit disc, built by lifting through covering maps, with a power map where
  a component contains a critical point. An induction on the number of preimages taken shows that,
  for small discs centered at points of `J`, these components are small, so by nonrecurrence each
  critical point in `J` is met at most once. The induction uses Koebe's one-quarter theorem and the
  fact that critical orbits outside `J` keep a positive distance from `J`. The latter follows from
  the same estimates at times of closest approach if the orbit never returns to a component of the
  complement of `J`, and otherwise from a study of the fixed points in `J` of the return map, where
  the absence of parabolic cycles is used. Bounded branching of the preimages of a disc of fixed
  size then gives the doubling property.

## References

* L. Carleson, Geometry of Julia sets, in B. Bielefeld and M. Lyubich (eds.), Problems in
  holomorphic dynamics (Stony Brook, 1992), arXiv:math/9205209; Stony Brook - Open Problems in
  Dynamical Systems, 1992, Carleson 4,
  https://www.math.stonybrook.edu/open-problems-dynamical-systems. UnsolvedMath record UM-05300025
  (`AMR-052-0025`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted

open Filter Topology

/-- The basin of infinity `A_∞(P)` of the polynomial `P`: the points whose orbit tends to `∞`. -/
def basinOfInfinity (P : Polynomial ℂ) : Set ℂ :=
  {z | Tendsto (fun n => ‖(fun w => P.eval w)^[n] z‖) atTop atTop}

/-- The Julia set `J(P) = ∂A_∞(P)` of the polynomial `P`. -/
noncomputable def juliaSet (P : Polynomial ℂ) : Set ℂ :=
  frontier (basinOfInfinity P)

/-- `Ω ⊆ ℂ` is a John domain with center `∞`: for some `ε > 0`, every `z₁ ∈ Ω` is joined to `∞` by
an arc `γ` in `Ω` (injective and continuous on `[0, ∞)`, with `|γ t| → ∞`) such that
`dist(γ t, ∂Ω) ≥ ε |γ t - z₁|` along the arc. -/
def IsJohnDomainAtInfinity (Ω : Set ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ z₁ ∈ Ω, ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Ici 0) ∧ Set.InjOn γ (Set.Ici 0) ∧
    γ 0 = z₁ ∧ (∀ t, 0 ≤ t → γ t ∈ Ω) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop ∧
    ∀ t, 0 ≤ t → ε * ‖γ t - z₁‖ ≤ Metric.infDist (γ t) (frontier Ω)

/-- `P` has a parabolic periodic point: `P^n(z) = z` for some `n ≥ 1` whose multiplier `(P^n)'(z)`
is a root of unity. -/
def HasParabolicCycle (P : Polynomial ℂ) : Prop :=
  ∃ z : ℂ, ∃ n : ℕ, 0 < n ∧ (fun w => P.eval w)^[n] z = z ∧
    ∃ m : ℕ, 0 < m ∧ (deriv ((fun w => P.eval w)^[n]) z) ^ m = 1

/-- Every critical point `c` of `P` in the Julia set is non-recurrent:
`c ∉ ω(c) = closure {P^n(c) : n ≥ 1}`. -/
def CriticalPointsInJuliaNonrecurrent (P : Polynomial ℂ) : Prop :=
  ∀ c ∈ juliaSet P, P.derivative.eval c = 0 →
    c ∉ closure (Set.range fun n : ℕ => (fun w => P.eval w)^[n + 1] c)

/-- Carleson's question, answered by Carleson, Jones and Yoccoz for every complex polynomial: for
`P` of degree at least `2`, the basin of infinity is a John domain if and only if `P` is
semi-hyperbolic, that is, has no parabolic periodic points and no recurrent critical point in its
Julia set. -/
def basinJohnIffSemiHyperbolic : Prop :=
  ∀ P : Polynomial ℂ, 2 ≤ P.natDegree →
    (IsJohnDomainAtInfinity (basinOfInfinity P) ↔
      ¬ HasParabolicCycle P ∧ CriticalPointsInJuliaNonrecurrent P)

section Helpers

open Metric Set

/-! ### The Green function of the basin of infinity -/

section

/-- The polynomial map `z ↦ P(z)`. -/
private def ev (P : Polynomial ℂ) : ℂ → ℂ := fun w => P.eval w

private lemma ev_continuous (P : Polynomial ℂ) : Continuous (ev P) := P.continuous

private lemma ev_differentiable (P : Polynomial ℂ) : Differentiable ℂ (ev P) := P.differentiable

private lemma evn_continuous (P : Polynomial ℂ) (n : ℕ) : Continuous (ev P)^[n] :=
  (ev_continuous P).iterate n

private lemma evn_differentiable (P : Polynomial ℂ) (n : ℕ) : Differentiable ℂ (ev P)^[n] :=
  (ev_differentiable P).iterate n

private lemma mem_basin {P : Polynomial ℂ} {z : ℂ} :
    z ∈ basinOfInfinity P ↔ Tendsto (fun n => ‖(ev P)^[n] z‖) atTop atTop := Iff.rfl

private lemma tendsto_reverse (P : Polynomial ℂ) :
    Tendsto (fun z : ℂ => ‖P.eval z‖ / ‖z‖ ^ P.natDegree) (cocompact ℂ) (𝓝 ‖P.leadingCoeff‖) := by
  have h1 : Tendsto (fun z : ℂ => ‖P.reverse.eval z⁻¹‖) (cocompact ℂ) (𝓝 ‖P.leadingCoeff‖) := by
    have h2 : Tendsto (fun z : ℂ => P.reverse.eval z⁻¹) (cocompact ℂ) (𝓝 (P.reverse.eval 0)) :=
      (P.reverse.continuous.tendsto 0).comp (by
        have := (tendsto_inv₀_cobounded' (α := ℂ)).mono_right nhdsWithin_le_nhds
        rwa [Metric.cobounded_eq_cocompact] at this)
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse] at h2
    exact h2.norm
  refine h1.congr' ?_
  have h0 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
    have := (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    filter_upwards [this] with z hz using hz
  filter_upwards [h0] with z hz
  let _ := invertibleOfNonzero hz
  have h3 := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z P
  rw [invOf_eq_inv] at h3
  rw [Polynomial.eval₂_id, Polynomial.eval₂_id] at h3
  have h4 : ‖P.eval z‖ = ‖P.reverse.eval z⁻¹‖ * ‖z‖ ^ P.natDegree := by
    rw [← norm_pow, ← norm_mul]
    exact congrArg norm h3.symm
  rw [h4, mul_div_assoc, div_self (pow_ne_zero _ (norm_ne_zero_iff.2 hz)), mul_one]

private lemma tendsto_eval_norm {P : Polynomial ℂ} (hP : 2 ≤ P.natDegree) :
    Tendsto (fun z : ℂ => ‖P.eval z‖) (cocompact ℂ) atTop :=
  P.tendsto_norm_atTop (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega))
    (tendsto_norm_cocompact_atTop)

private lemma growth {P : Polynomial ℂ} (hP : 2 ≤ P.natDegree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |Real.posLog ‖P.eval z‖ - P.natDegree * Real.posLog ‖z‖| ≤ C := by
  set E : ℂ → ℝ := fun z => Real.posLog ‖P.eval z‖ - P.natDegree * Real.posLog ‖z‖ with hE
  have hcont : Continuous E := by
    have := P.continuous
    fun_prop
  have hlead : ‖P.leadingCoeff‖ ≠ 0 := by
    rw [norm_ne_zero_iff, Polynomial.leadingCoeff_ne_zero]
    rintro rfl; simp at hP
  have hlim : Tendsto E (cocompact ℂ) (𝓝 (Real.log ‖P.leadingCoeff‖)) := by
    refine ((Real.continuousAt_log hlead).tendsto.comp (tendsto_reverse P)).congr' ?_
    filter_upwards [(tendsto_eval_norm hP).eventually_ge_atTop 1,
      (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1] with z h1 h2
    have h3 : (0 : ℝ) < ‖z‖ := by linarith
    simp only [hE, Function.comp]
    rw [Real.posLog_eq_log (by rwa [abs_norm]), Real.posLog_eq_log (by rwa [abs_norm]),
      Real.log_div (by linarith) (by positivity), Real.log_pow]
  have h1 := hlim.eventually (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨K, hK, hK'⟩ := mem_cocompact.1 h1
  obtain ⟨C, hC⟩ := (hK.image hcont).isBounded.exists_norm_le
  refine ⟨max C (|Real.log ‖P.leadingCoeff‖| + 1), le_max_of_le_right (by positivity), fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact le_max_of_le_left (hC _ (mem_image_of_mem _ hz))
  · have h2 : dist (E z) (Real.log ‖P.leadingCoeff‖) < 1 := hK' hz
    rw [Real.dist_eq] at h2
    refine le_max_of_le_right ?_
    have h3 := abs_sub_abs_le_abs_sub (E z) (Real.log ‖P.leadingCoeff‖)
    change |E z| ≤ _
    linarith

/-- The properties of the Green function of the basin of infinity that the proof uses. -/
private structure IsGreen (P : Polynomial ℂ) (G : ℂ → ℝ) : Prop where
  cont : Continuous G
  nonneg : ∀ z, 0 ≤ G z
  eq : ∀ z, G (ev P z) = P.natDegree * G z
  pos_iff : ∀ z, 0 < G z ↔ z ∈ basinOfInfinity P
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |G z - Real.posLog ‖z‖| ≤ C
  holo : ∀ p δ, 0 < δ → closedBall p δ ⊆ basinOfInfinity P →
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball p δ) ∧ ∀ z ∈ ball p δ, ‖h z‖ = Real.exp (G z)

private lemma exists_green {P : Polynomial ℂ} (hP : 2 ≤ P.natDegree) : ∃ G, IsGreen P G := by
  obtain ⟨C, hC0, hC⟩ := growth hP
  set d : ℝ := (P.natDegree : ℝ) with hd
  have hd2 : (2 : ℝ) ≤ d := by rw [hd]; exact_mod_cast hP
  have hd0 : (0 : ℝ) < d := by linarith
  set g : ℕ → ℂ → ℝ := fun n z => Real.posLog ‖(ev P)^[n] z‖ / d ^ n with hg
  have hstep : ∀ z n, dist (g n z) (g (n + 1) z) ≤ C / 2 * (1 / 2) ^ n := by
    intro z n
    have h1 := hC ((ev P)^[n] z)
    have h2 : g (n + 1) z - g n z =
        (Real.posLog ‖P.eval ((ev P)^[n] z)‖ - d * Real.posLog ‖(ev P)^[n] z‖) / d ^ (n + 1) := by
      simp only [hg, Function.iterate_succ_apply', ev]
      rw [pow_succ]
      field_simp
    rw [dist_comm, Real.dist_eq, h2, abs_div, abs_of_pos (pow_pos hd0 _)]
    have h3 : (2 : ℝ) ^ (n + 1) ≤ d ^ (n + 1) := by gcongr
    calc _ ≤ C / 2 ^ (n + 1) := by gcongr
      _ = _ := by rw [pow_succ, one_div, inv_pow]; field_simp
  have hcau : ∀ z, CauchySeq fun n => g n z := fun z =>
    cauchySeq_of_le_geometric _ _ (by norm_num) (hstep z)
  choose G hG using fun z => cauchySeq_tendsto_of_complete (hcau z)
  have hdist : ∀ z n, dist (g n z) (G z) ≤ C * (1 / 2) ^ n := by
    intro z n
    have := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (hstep z) (hG z) n
    calc _ ≤ _ := this
      _ = _ := by ring
  have hbound : ∀ z, |G z - Real.posLog ‖z‖| ≤ C := by
    intro z
    have := hdist z 0
    rw [dist_comm, Real.dist_eq] at this
    simpa [hg] using this
  have hgc : ∀ n, Continuous (g n) := by
    intro n
    have := evn_continuous P n
    fun_prop
  have hunif : TendstoUniformly g G atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
    rw [mul_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds hε)] with n hn z
    rw [dist_comm]; exact (hdist z n).trans_lt hn
  have hcont : Continuous G := hunif.continuous (Frequently.of_forall hgc)
  have hnn : ∀ z, 0 ≤ G z := fun z => ge_of_tendsto' (hG z) fun n =>
    div_nonneg Real.posLog_nonneg (by positivity)
  have heq : ∀ z, G (ev P z) = d * G z := by
    intro z
    have h1 : Tendsto (fun n => g (n + 1) z) atTop (𝓝 (G z)) :=
      (tendsto_add_atTop_iff_nat 1).2 (hG z)
    have h2 := h1.const_mul d
    refine tendsto_nhds_unique (hG (ev P z)) (h2.congr fun n => ?_)
    simp only [hg, Function.iterate_succ_apply]
    rw [pow_succ]
    field_simp
  have heqn : ∀ n z, G ((ev P)^[n] z) = d ^ n * G z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [Function.iterate_succ_apply', heq, ih, pow_succ]; ring
  have hpos : ∀ z, 0 < G z ↔ z ∈ basinOfInfinity P := by
    intro z
    rw [mem_basin]
    constructor
    · intro hz
      have h1 : Tendsto (fun n : ℕ => d ^ n * G z - C) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          ((tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const hz)
      have h2 : Tendsto (fun n : ℕ => Real.posLog ‖(ev P)^[n] z‖) atTop atTop := by
        refine tendsto_atTop_mono (fun n => ?_) h1
        have := (abs_le.1 (hbound ((ev P)^[n] z))).2
        rw [heqn] at this; linarith
      refine tendsto_atTop_mono (fun n => ?_) h2
      simpa using Real.posLog_le_abs ‖(ev P)^[n] z‖
    · intro hz
      obtain ⟨n, hn⟩ := (hz.eventually_ge_atTop (Real.exp (C + 1))).exists
      have h1 : 1 ≤ ‖(ev P)^[n] z‖ := le_trans (Real.one_le_exp (by linarith)) hn
      have h2 : C + 1 ≤ Real.posLog ‖(ev P)^[n] z‖ := by
        rw [Real.posLog_eq_log (by rwa [abs_norm])]
        exact (Real.le_log_iff_exp_le (by linarith)).2 hn
      have h3 := (abs_le.1 (hbound ((ev P)^[n] z))).1
      rw [heqn] at h3
      by_contra h4
      have h5 : G z = 0 := le_antisymm (not_lt.1 h4) (hnn z)
      rw [h5] at h3; linarith
  refine ⟨G, hcont, hnn, heq, hpos, ⟨C, hC0, hbound⟩, ?_⟩
  intro p δ hδ hsub
  -- a uniform lower bound
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall p δ).exists_isMinOn
    ⟨p, mem_closedBall_self hδ.le⟩ hcont.continuousOn
  have hg0 : 0 < G z₀ := (hpos z₀).2 (hsub hz₀)
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (r := d) (by linarith)).atTop_mul_const
    hg0).eventually_ge_atTop (C + 1) |>.exists_forall_of_atTop
  have hbig : ∀ n ≥ N, ∀ z ∈ closedBall p δ, 1 < ‖(ev P)^[n] z‖ := by
    intro n hn z hz
    have h1 := (abs_le.1 (hbound ((ev P)^[n] z))).2
    rw [heqn] at h1
    have h2 : d ^ n * G z₀ ≤ d ^ n * G z :=
      mul_le_mul_of_nonneg_left (hmin hz) (by positivity)
    have h3 := hN n hn
    have h4 : 0 < Real.posLog ‖(ev P)^[n] z‖ := by linarith
    by_contra h5
    have := (Real.posLog_eq_zero_iff ‖(ev P)^[n] z‖).2 (by rw [abs_norm]; exact not_lt.1 h5)
    linarith
  have hlog : ∀ n, ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball p δ) ∧
      ∀ z ∈ ball p δ, Complex.exp (L z) = (ev P)^[n + N] z := by
    intro n
    have hne : ∀ z ∈ ball p δ, (ev P)^[n + N] z ≠ 0 := by
      intro z hz h0
      have := hbig (n + N) (by omega) z (ball_subset_closedBall hz)
      rw [h0, norm_zero] at this; linarith
    obtain ⟨L, hL1, -, hL2⟩ :=
      MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball p δ _
        (evn_differentiable P (n + N)).differentiableOn hne
        (Complex.log ((ev P)^[n + N] p))
        (Complex.exp_log (hne p (mem_ball_self hδ))) (mem_ball_self hδ)
    exact ⟨L, hL1, hL2⟩
  choose L hL1 hL2 using hlog
  set F : ℕ → ℂ → ℂ := fun n z => Complex.exp (-(L n z / (d : ℂ) ^ (n + N))) with hF
  have hFnorm : ∀ n, ∀ z ∈ ball p δ, ‖F n z‖ = Real.exp (-(g (n + N) z)) := by
    intro n z hz
    have h1 : 1 < ‖(ev P)^[n + N] z‖ := hbig (n + N) (by omega) z (ball_subset_closedBall hz)
    have h2 : (L n z).re = Real.log ‖(ev P)^[n + N] z‖ := by
      rw [← hL2 n z hz, Complex.norm_exp, Real.log_exp]
    rw [hF, Complex.norm_exp]
    congr 1
    rw [Complex.neg_re, ← Complex.ofReal_pow, Complex.div_ofReal_re, h2, hg]
    simp only
    rw [Real.posLog_eq_log (by rw [abs_norm]; exact h1.le)]
  obtain ⟨φ, hφ, E, hE, hlim⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel
    (isOpen_ball (x := p) (ε := δ)) F
    (fun n => (((hL1 n).div_const _).neg).cexp)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball (C := 1) zero_le_one (fun n z hz => by
        rw [hFnorm n z hz, Real.exp_le_one_iff]
        have : 0 ≤ g (n + N) z := div_nonneg Real.posLog_nonneg (by positivity)
        linarith))
  have hEn : ∀ z ∈ ball p δ, ‖E z‖ = Real.exp (-(G z)) := by
    intro z hz
    have h1 := (hlim.tendsto_at hz).norm
    have h2 : Tendsto (fun n => Real.exp (-(g (φ n + N) z))) atTop (𝓝 (Real.exp (-(G z)))) :=
      (Real.continuous_exp.tendsto _).comp (((hG z).comp
        ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)).neg)
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hFnorm _ z hz).symm)
  have hE0 : ∀ z ∈ ball p δ, E z ≠ 0 := by
    intro z hz h0
    have := hEn z hz
    rw [h0, norm_zero] at this
    exact (Real.exp_pos _).ne this
  refine ⟨fun z => (E z)⁻¹, hE.inv hE0, fun z hz => ?_⟩
  rw [norm_inv, hEn z hz, ← Real.exp_neg, neg_neg]

section green
variable {P : Polynomial ℂ} {G : ℂ → ℝ}

private lemma IsGreen.eqn (hG : IsGreen P G) (n : ℕ) (z : ℂ) :
    G ((ev P)^[n] z) = (P.natDegree : ℝ) ^ n * G z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hG.eq, ih, pow_succ]; ring

private lemma IsGreen.zero_iff (hG : IsGreen P G) (z : ℂ) : G z = 0 ↔ z ∉ basinOfInfinity P := by
  rw [← hG.pos_iff, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (hG.nonneg z)⟩

private lemma isOpen_basin (hG : IsGreen P G) : IsOpen (basinOfInfinity P) := by
  have : basinOfInfinity P = G ⁻¹' Ioi 0 := by ext z; exact (hG.pos_iff z).symm
  rw [this]; exact isOpen_Ioi.preimage hG.cont

private lemma isClosed_julia : IsClosed (juliaSet P) := isClosed_frontier

private lemma julia_notMem (hG : IsGreen P G) {z : ℂ} (hz : z ∈ juliaSet P) :
    z ∉ basinOfInfinity P := by
  rw [juliaSet, (isOpen_basin hG).frontier_eq] at hz
  exact hz.2

private lemma julia_green (hG : IsGreen P G) {z : ℂ} (hz : z ∈ juliaSet P) : G z = 0 :=
  (hG.zero_iff z).2 (julia_notMem hG hz)

/-- Sublevel sets of the Green function are bounded. -/
private lemma green_bdd (hG : IsGreen P G) (c : ℝ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ z, G z ≤ c → ‖z‖ ≤ R := by
  obtain ⟨C, hC0, hC⟩ := hG.bound
  refine ⟨Real.exp (|c| + C), Real.one_le_exp (by positivity), fun z hz => ?_⟩
  have h1 := (abs_le.1 (hC z)).1
  have h2 : Real.posLog ‖z‖ ≤ |c| + C := by linarith [le_abs_self c]
  by_cases h3 : 1 ≤ ‖z‖
  · rw [Real.posLog_eq_log (by rwa [abs_norm])] at h2
    exact (Real.log_le_iff_le_exp (by linarith)).1 h2
  · exact (not_le.1 h3).le.trans (Real.one_le_exp (by positivity))

private lemma isCompact_julia (hG : IsGreen P G) : IsCompact (juliaSet P) := by
  obtain ⟨R, -, hR⟩ := green_bdd hG 0
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_julia fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  exact hR z (julia_green hG hz).le

private lemma exists_fixed (hP : 2 ≤ P.natDegree) : ∃ z, ev P z = z := by
  have h1 : (P - Polynomial.X).natDegree = P.natDegree := by
    apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    rw [Polynomial.natDegree_X]; omega
  obtain ⟨z, hz⟩ := Complex.exists_root (f := P - Polynomial.X)
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega))
  refine ⟨z, ?_⟩
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X] at hz
  exact sub_eq_zero.1 hz

private lemma green_of_fixed (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {z : ℂ} {n : ℕ} (hn : 0 < n)
    (h : (ev P)^[n] z = z) : G z = 0 := by
  have h1 := hG.eqn n z
  rw [h] at h1
  have h2 : (2 : ℝ) ≤ P.natDegree := by exact_mod_cast hP
  have h3 : (2 : ℝ) ≤ (P.natDegree : ℝ) ^ n :=
    h2.trans (le_self_pow₀ (by linarith) (by omega))
  have := hG.nonneg z
  nlinarith

private lemma basin_ne_univ (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) :
    basinOfInfinity P ≠ univ := by
  obtain ⟨z, hz⟩ := exists_fixed hP
  intro h
  exact (hG.zero_iff z).1 (green_of_fixed hP hG (n := 1) one_pos hz) (h ▸ mem_univ z)

/-- Everything outside a large disc is in the basin. -/
private lemma basin_of_large (hG : IsGreen P G) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z, R < ‖z‖ → z ∈ basinOfInfinity P := by
  obtain ⟨R, h1, hR⟩ := green_bdd hG 0
  refine ⟨R, h1, fun z hz => ?_⟩
  by_contra h
  exact absurd (hR z ((hG.zero_iff z).2 h).le) (not_le.2 hz)

private lemma nonempty_basin (hG : IsGreen P G) : (basinOfInfinity P).Nonempty := by
  obtain ⟨R, h1, hR⟩ := basin_of_large hG
  refine ⟨((R + 1 : ℝ) : ℂ), hR _ ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith

private lemma nonempty_julia (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) : (juliaSet P).Nonempty :=
  nonempty_frontier_iff.2 ⟨nonempty_basin hG, basin_ne_univ hP hG⟩

private lemma ev_isOpenMap (hP : 2 ≤ P.natDegree) : IsOpenMap (ev P) :=
  (P.isOpenQuotientMap_eval (by omega)).isOpenMap

private lemma basin_ev_iff (hG : IsGreen P G) (hP : 2 ≤ P.natDegree) (z : ℂ) :
    ev P z ∈ basinOfInfinity P ↔ z ∈ basinOfInfinity P := by
  rw [← hG.pos_iff, ← hG.pos_iff, hG.eq]
  have : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  exact mul_pos_iff_of_pos_left this

private lemma julia_ev_iff (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (z : ℂ) :
    ev P z ∈ juliaSet P ↔ z ∈ juliaSet P := by
  have h1 := (ev_isOpenMap hP).preimage_frontier_eq_frontier_preimage (ev_continuous P)
    (basinOfInfinity P)
  have h2 : ev P ⁻¹' basinOfInfinity P = basinOfInfinity P := by
    ext z; exact basin_ev_iff hG hP z
  rw [h2] at h1
  change z ∈ ev P ⁻¹' frontier (basinOfInfinity P) ↔ _
  rw [h1]; rfl

private lemma julia_evn_iff (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (n : ℕ) (z : ℂ) :
    (ev P)^[n] z ∈ juliaSet P ↔ z ∈ juliaSet P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', julia_ev_iff hP hG, ih]

private lemma basin_evn_iff (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (n : ℕ) (z : ℂ) :
    (ev P)^[n] z ∈ basinOfInfinity P ↔ z ∈ basinOfInfinity P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', basin_ev_iff hG hP, ih]

private lemma interior_julia (hG : IsGreen P G) : interior (juliaSet P) = ∅ := by
  have h := interior_frontier (isOpen_basin hG).isClosed_compl
  rwa [frontier_compl] at h

private lemma exists_basin_near (hG : IsGreen P G) {x : ℂ} (hx : x ∈ juliaSet P) {s : ℝ}
    (hs : 0 < s) :
    ∃ z ∈ ball x s, z ∈ basinOfInfinity P := by
  rw [juliaSet, (isOpen_basin hG).frontier_eq] at hx
  obtain ⟨z, hz, h⟩ := Metric.mem_closure_iff.1 hx.1 s hs
  exact ⟨z, by rwa [mem_ball, dist_comm], hz⟩

/-- A connected set that misses the Julia set and meets the basin lies in the basin. -/
private lemma subset_basin_of_connected (hG : IsGreen P G) {E : Set ℂ} (hE : IsPreconnected E)
    (hd : ∀ z ∈ E, z ∉ juliaSet P) {z : ℂ} (hz : z ∈ E) (hzA : z ∈ basinOfInfinity P) :
    E ⊆ basinOfInfinity P := by
  refine hE.subset_of_closure_inter_subset (isOpen_basin hG) ⟨z, hz, hzA⟩ fun w hw => ?_
  by_contra h
  refine hd w hw.2 ?_
  rw [juliaSet, (isOpen_basin hG).frontier_eq]
  exact ⟨hw.1, h⟩

private lemma ball_disjoint_julia {z : ℂ} {r : ℝ} (hr : r ≤ infDist z (juliaSet P)) {w : ℂ}
    (hw : w ∈ ball z r) : w ∉ juliaSet P := by
  intro h
  have := infDist_le_dist_of_mem (x := z) h
  rw [mem_ball, dist_comm] at hw
  linarith

private lemma ball_subset_basin (hG : IsGreen P G) {z : ℂ} (hz : z ∈ basinOfInfinity P) {r : ℝ}
    (hr : r ≤ infDist z (juliaSet P)) : ball z r ⊆ basinOfInfinity P := by
  by_cases h0 : 0 < r
  · exact subset_basin_of_connected hG (convex_ball z r).isPreconnected
      (fun w hw => ball_disjoint_julia hr hw) (mem_ball_self h0) hz
  · rw [ball_eq_empty.2 (not_lt.1 h0)]; exact empty_subset _

private lemma infDist_julia_pos (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {z : ℂ}
    (hz : z ∉ juliaSet P) : 0 < infDist z (juliaSet P) :=
  (isClosed_julia.notMem_iff_infDist_pos (nonempty_julia hP hG)).1 hz

/-- Harnack's inequality for the Green function. -/
private lemma harnack (hG : IsGreen P G) {p q : ℂ} {δ : ℝ} (hsub : ball p δ ⊆ basinOfInfinity P)
    (hq : dist q p ≤ δ / 2) : G q ≤ 5 * G p ∧ G p ≤ 5 * G q := by
  rcases le_or_gt δ 0 with hδ | hδ
  · have : q = p := by
      have := dist_nonneg (x := q) (y := p)
      exact dist_le_zero.1 (by linarith)
    subst this
    have := hG.nonneg q
    constructor <;> linarith
  set r := 3 / 4 * δ with hr
  have hr0 : 0 < r := by positivity
  have hsub' : closedBall p r ⊆ basinOfInfinity P :=
    (closedBall_subset_ball (by rw [hr]; linarith)).trans hsub
  obtain ⟨h, hh, hnorm⟩ := hG.holo p r hr0 hsub'
  have hne : ∀ z ∈ ball p r, h z ≠ 0 := by
    intro z hz h0
    have := hnorm z hz
    rw [h0, norm_zero] at this
    exact (Real.exp_pos _).ne this
  have hp : p ∈ ball p r := mem_ball_self hr0
  obtain ⟨L, hL, -, hL2⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball p r h hh hne
    (Complex.log (h p)) (Complex.exp_log (hne p hp)) hp
  have hre : ∀ z ∈ ball p r, (L z).re = G z := by
    intro z hz
    have := hnorm z hz
    rw [← hL2 z hz, Complex.norm_exp] at this
    exact Real.exp_injective this
  have hpos : ∀ z ∈ ball p r, 0 < G z := fun z hz =>
    (hG.pos_iff z).2 (hsub' (ball_subset_closedBall hz))
  have hden : ∀ z ∈ ball p r, L z + (starRingEnd ℂ) (L p) ≠ 0 := by
    intro z hz h0
    have h1 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re, hre z hz, hre p hp] at h1
    linarith [hpos z hz, hpos p hp]
  set φ : ℂ → ℂ := fun z => (L z - L p) / (L z + (starRingEnd ℂ) (L p)) with hφ
  have hφd : DifferentiableOn ℂ φ (ball p r) := by
    refine (hL.sub_const _).div (hL.add_const _) hden
  have key : ∀ z ∈ ball p r, ‖L z - L p‖ ≤ ‖L z + (starRingEnd ℂ) (L p)‖ := by
    intro z hz
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im, hre z hz, hre p hp]
    nlinarith [hpos z hz, hpos p hp, mul_pos (hpos z hz) (hpos p hp)]
  have hφp : φ p = 0 := by simp [hφ]
  have hmaps : MapsTo φ (ball p r) (closedBall (φ p) 1) := by
    intro z hz
    rw [hφp, mem_closedBall_zero_iff, hφ, norm_div]
    exact div_le_one_of_le₀ (key z hz) (norm_nonneg _)
  have hqr : q ∈ ball p r := by rw [mem_ball, hr]; linarith
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφd hmaps hqr
  rw [hφp, dist_zero_right, hφ, norm_div] at h1
  have h2 : ‖L q - L p‖ / ‖L q + (starRingEnd ℂ) (L p)‖ ≤ 2 / 3 := by
    refine h1.trans ?_
    calc 1 / r * dist q p ≤ 1 / r * (δ / 2) := by gcongr
      _ = 2 / 3 := by rw [hr]; field_simp; norm_num
  rw [div_le_iff₀ (norm_pos_iff.2 (hden q hqr))] at h2
  have h3 : ‖L q - L p‖ ^ 2 ≤ (2 / 3) ^ 2 * ‖L q + (starRingEnd ℂ) (L p)‖ ^ 2 := by
    rw [← mul_pow]; gcongr
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at h3
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im, hre q hqr, hre p hp] at h3
  have hq0 := hpos q hqr
  have hp0 := hpos p hp
  have h4 : 9 * (G q - G p) ^ 2 ≤ 4 * (G q + G p) ^ 2 := by
    nlinarith [sq_nonneg ((L q).im + -(L p).im)]
  have h5 : |3 * (G q - G p)| ≤ |2 * (G q + G p)| := by
    rw [← sq_le_sq]; nlinarith
  rw [abs_of_pos (a := 2 * (G q + G p)) (by linarith)] at h5
  constructor
  · linarith [le_abs_self (3 * (G q - G p))]
  · linarith [neg_abs_le (3 * (G q - G p))]

/-- The Green function has no local maximum in the basin. -/
private lemma no_localMax (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {p : ℂ}
    (hp : p ∈ basinOfInfinity P) : ¬ IsLocalMax G p := by
  intro hmax
  set V : Set ℂ := {z | ∀ᶠ w in 𝓝 z, G w = G p} with hV
  have hVo : IsOpen V := isOpen_setOfPred_eventually_nhds
  -- propagation on balls
  have key : ∀ z δ, 0 < δ → closedBall z δ ⊆ basinOfInfinity P → ∀ v ∈ ball z δ,
      IsLocalMax G v → ∀ w ∈ ball z δ, G w = G v := by
    intro z δ hδ hsub v hv hmaxv w hw
    obtain ⟨h, hh, hnorm⟩ := hG.holo z δ hδ hsub
    have hmem : ∀ᶠ u in 𝓝 v, u ∈ ball z δ := isOpen_ball.mem_nhds hv
    have h1 : IsLocalMax (norm ∘ h) v := by
      filter_upwards [hmem, hmaxv] with u hu h2
      simp only [Function.comp, hnorm u hu, hnorm v hv]
      exact Real.exp_le_exp.2 h2
    have h2 : ∀ᶠ u in 𝓝 v, h u = h v := Complex.eventually_eq_of_isLocalMax_norm
      (hmem.mono fun u hu => (hh u hu).differentiableAt (isOpen_ball.mem_nhds hu)) h1
    have h3 : EqOn h (fun _ => h v) (ball z δ) :=
      (hh.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_ball z δ).isPreconnected hv h2
    have h4 := hnorm w hw
    rw [h3 hw, hnorm v hv] at h4
    exact (Real.exp_injective h4).symm
  have hcl : ∀ z ∈ basinOfInfinity P, ∃ δ > 0, closedBall z δ ⊆ basinOfInfinity P := fun z hz =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_basin hG).mem_nhds hz)
  have hpV : p ∈ V := by
    obtain ⟨δ, hδ, hsub⟩ := hcl p hp
    filter_upwards [ball_mem_nhds p hδ] with w hw
    exact key p δ hδ hsub p (mem_ball_self hδ) hmax w hw
  have hVc : IsClosed V := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have h1 : V ⊆ G ⁻¹' {G p} := fun w hw => hw.self_of_nhds
    have h2 : G z = G p := closure_minimal h1 (isClosed_singleton.preimage hG.cont) hz
    have hzA : z ∈ basinOfInfinity P := by rw [← hG.pos_iff, h2]; exact (hG.pos_iff p).2 hp
    obtain ⟨δ, hδ, hsub⟩ := hcl z hzA
    obtain ⟨v, hv, hzv⟩ := Metric.mem_closure_iff.1 hz δ hδ
    have hv' : v ∈ ball z δ := by rwa [mem_ball, dist_comm]
    have hvm : IsLocalMax G v := by
      filter_upwards [hv] with u hu
      rw [hu, hv.self_of_nhds]
    filter_upwards [ball_mem_nhds z hδ] with w hw
    rw [key z δ hδ hsub v hv' hvm w hw, hv.self_of_nhds]
  have huniv : V = univ := IsClopen.eq_univ ⟨hVc, hVo⟩ ⟨p, hpV⟩
  obtain ⟨z, hz⟩ := exists_fixed hP
  have h1 := green_of_fixed hP hG (n := 1) one_pos hz
  have h2 : z ∈ V := huniv ▸ mem_univ z
  have h3 := (hG.pos_iff p).2 hp
  rw [← (show G z = G p from h2.self_of_nhds), h1] at h3
  exact lt_irrefl _ h3

end green

end

/-! ### Maxima of the Green function and rescaled iterates -/

section

/-- The maximum of `G` on the closed disc of centre `x` and radius `s`. -/
private noncomputable def gmax (G : ℂ → ℝ) (x : ℂ) (s : ℝ) : ℝ := sSup (G '' closedBall x s)

/-- The rescaled iterate `z ↦ Pⁿ(x + s z)`. -/
private noncomputable def rs (P : Polynomial ℂ) (n : ℕ) (x : ℂ) (s : ℝ) : ℂ → ℂ :=
  fun z => (ev P)^[n] (x + (s : ℂ) * z)

/-- The doubling property of the maxima of the Green function at Julia points. -/
private def Doubling (P : Polynomial ℂ) (G : ℂ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ juliaSet P, ∀ s, 0 < s → s ≤ 1 → gmax G x s ≤ C * gmax G x (s / 2)

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

private lemma le_gmax (hG : IsGreen P G) {x z : ℂ} {s : ℝ} (hz : dist z x ≤ s) : G z ≤ gmax G x s :=
  le_csSup ((isCompact_closedBall x s).image hG.cont).bddAbove (mem_image_of_mem _ hz)

private lemma exists_gmax (hG : IsGreen P G) (x : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ z, dist z x ≤ s ∧ G z = gmax G x s := by
  obtain ⟨z, hz, h⟩ := ((isCompact_closedBall x s).image hG.cont).sSup_mem
    ((nonempty_closedBall.2 hs).image _)
  exact ⟨z, hz, h⟩

private lemma gmax_le (hG : IsGreen P G) {x : ℂ} {s c : ℝ} (hs : 0 ≤ s)
    (h : ∀ z, dist z x ≤ s → G z ≤ c) :
    gmax G x s ≤ c := by
  obtain ⟨z, hz, h'⟩ := exists_gmax hG x hs
  exact h' ▸ h z hz

private lemma gmax_mono (hG : IsGreen P G) (x : ℂ) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    gmax G x s ≤ gmax G x t :=
  gmax_le hG hs fun _ hz => le_gmax hG (hz.trans h)

private lemma gmax_nonneg (hG : IsGreen P G) (x : ℂ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ gmax G x s := by
  obtain ⟨z, -, h⟩ := exists_gmax hG x hs
  exact h ▸ hG.nonneg z

private lemma gmax_pos (hG : IsGreen P G) {x : ℂ} (hx : x ∈ juliaSet P) {s : ℝ} (hs : 0 < s) :
    0 < gmax G x s := by
  obtain ⟨z, hz, hzA⟩ := exists_basin_near hG hx hs
  exact ((hG.pos_iff z).2 hzA).trans_le (le_gmax hG (mem_ball.1 hz).le)

private lemma gmax_lower (hG : IsGreen P G) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ juliaSet P, c ≤ gmax G x s := by
  by_contra h
  push Not at h
  choose x hx hlt using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_julia hG).tendsto_subseq hx
  obtain ⟨z, hz, hzA⟩ := exists_basin_near hG ha (half_pos hs)
  have h1 : ∀ᶠ n in atTop, G z ≤ 1 / (((φ n : ℕ) : ℝ) + 1) := by
    filter_upwards [hlim.eventually (ball_mem_nhds a (half_pos hs))] with n hn
    refine (le_gmax hG ?_).trans (hlt (φ n)).le
    have h2 := dist_triangle_right z (x (φ n)) a
    rw [mem_ball] at hz
    simp only [Function.comp] at hn
    linarith [mem_ball.1 hn]
  have h2 : G z ≤ 0 := ge_of_tendsto
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) h1
  exact absurd ((hG.pos_iff z).2 hzA) (not_lt.2 h2)

private lemma gmax_upper (hG : IsGreen P G) (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ juliaSet P, ∀ z, dist z x ≤ S → G z ≤ C := by
  obtain ⟨R, -, hR⟩ := green_bdd hG 0
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) (R + S)).image hG.cont).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun x hx z hz => le_max_of_le_left (hC ⟨z, ?_, rfl⟩)⟩
  have h1 := hR x (julia_green hG hx).le
  rw [mem_closedBall_zero_iff]
  have : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by simpa using norm_add_le x (z - x)
  rw [dist_eq_norm] at hz
  linarith

private lemma degree_two (hP : 2 ≤ P.natDegree) : (2 : ℝ) ≤ P.natDegree := by exact_mod_cast hP

private lemma exists_norm_aux (hP : 2 ≤ P.natDegree) {g : ℝ} (hg : 0 < g) {C : ℝ} (hC : g ≤ C) :
    ∃ n : ℕ, 1 ≤ (P.natDegree : ℝ) ^ n * g ∧
      (P.natDegree : ℝ) ^ n * g ≤ max C P.natDegree := by
  have hd := degree_two hP
  have h1 : ∃ n : ℕ, 1 ≤ (P.natDegree : ℝ) ^ n * g :=
    (((tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const
      hg).eventually_ge_atTop 1).exists
  classical
  refine ⟨Nat.find h1, Nat.find_spec h1, ?_⟩
  rcases h : Nat.find h1 with _ | k
  · simp [hC]
  · have h2 := Nat.find_min h1 (m := k) (by omega)
    push Not at h2
    refine le_max_of_le_right ?_
    rw [pow_succ]
    nlinarith

/-- Normalisation of a scale by the Green function. -/
private lemma exists_normalised (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (S : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ juliaSet P, ∀ s, 0 < s → s ≤ S → ∃ n : ℕ,
      1 ≤ (P.natDegree : ℝ) ^ n * gmax G x s ∧ (P.natDegree : ℝ) ^ n * gmax G x s ≤ C := by
  obtain ⟨C, -, hC⟩ := gmax_upper hG S
  refine ⟨max C P.natDegree, le_max_of_le_right (by linarith [degree_two hP]),
    fun x hx s hs hs1 => ?_⟩
  exact exists_norm_aux hP (gmax_pos hG hx hs)
    (gmax_le hG hs.le fun z hz => hC x hx z (hz.trans hs1))

private lemma rs_zero (n : ℕ) (x : ℂ) (s : ℝ) : rs P n x s 0 = (ev P)^[n] x := by simp [rs]

private lemma rs_differentiable (n : ℕ) (x : ℂ) (s : ℝ) : Differentiable ℂ (rs P n x s) :=
  (evn_differentiable P n).comp (by fun_prop)

private lemma dist_rs_arg (x : ℂ) {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    dist (x + (s : ℂ) * z) x = s * ‖z‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs]

private lemma green_rs (hG : IsGreen P G) (n : ℕ) (x : ℂ) (s : ℝ) (z : ℂ) :
    G (rs P n x s z) = (P.natDegree : ℝ) ^ n * G (x + (s : ℂ) * z) := hG.eqn n _

private lemma green_rs_le (hG : IsGreen P G) (n : ℕ) (x : ℂ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) : G (rs P n x s z) ≤ (P.natDegree : ℝ) ^ n * gmax G x (s * r) := by
  rw [green_rs hG]
  refine mul_le_mul_of_nonneg_left (le_gmax hG ?_) (by positivity)
  rw [dist_rs_arg x hs]; gcongr

private lemma exists_green_rs (hG : IsGreen P G) (n : ℕ) (x : ℂ) {s : ℝ} (hs : 0 < s) {r : ℝ}
    (hr : 0 ≤ r) : ∃ z, ‖z‖ ≤ r ∧
      G (rs P n x s z) = (P.natDegree : ℝ) ^ n * gmax G x (s * r) := by
  obtain ⟨w, hw, h⟩ := exists_gmax hG x (mul_nonneg hs.le hr)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨(w - x) / s, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_iff₀ hs,
      ← dist_eq_norm, mul_comm]
    exact hw
  · rw [green_rs hG, mul_div_cancel₀ _ hs', add_sub_cancel, h]

/-- Montel's theorem for rescaled iterates with bounded Green function. -/
private lemma rs_subseq (hG : IsGreen P G) {C : ℝ} (n : ℕ → ℕ) (x : ℕ → ℂ) (s : ℕ → ℝ)
    (hb : ∀ j, ∀ z ∈ ball (0 : ℂ) 1, G (rs P (n j) (x j) (s j) z) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun j => rs P (n (φ j)) (x (φ j)) (s (φ j))) F atTop
        (ball 0 1) := by
  obtain ⟨R, hR1, hR⟩ := green_bdd hG C
  exact MathlibExt.Analysis.Complex.NormalFamilies.montel isOpen_ball
    (fun j => rs P (n j) (x j) (s j)) (fun j => (rs_differentiable _ _ _).differentiableOn)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball (C := R) (by linarith) fun j z hz => hR _ (hb j z hz))

private lemma lim_subseq {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : TendstoLocallyUniformlyOn F f atTop U) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    TendstoLocallyUniformlyOn (fun j => F (ψ j)) f atTop U := fun u hu y hy => by
  obtain ⟨t, ht, h⟩ := h u hu y hy
  exact ⟨t, ht, hψ.tendsto_atTop.eventually h⟩

private lemma lim_comp {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (h : TendstoLocallyUniformlyOn F f atTop (ball 0 1)) {z : ℕ → ℂ} {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun j => F j (z j)) atTop (𝓝 (f a)) := by
  refine h.tendsto_comp (hf.continuousOn a ha) ha (tendsto_nhdsWithin_iff.2 ⟨hz, ?_⟩)
  exact hz.eventually (isOpen_ball.mem_nhds ha)

/-- A limit of rescaled iterates centred at Julia points is constant as soon as it maps a
neighbourhood of `0` to the filled Julia set. -/
private lemma limit_const (hG : IsGreen P G) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (h0 : F 0 ∈ juliaSet P) {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ z ∈ ball (0 : ℂ) ρ, G (F z) = 0) : ∀ z ∈ ball (0 : ℂ) 1, F z = F 0 := by
  have hmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF' := hF.analyticOnNhd isOpen_ball
  rcases (hF' 0 hmem).eventually_constant_or_nhds_le_map_nhds with h | h
  · intro z hz1
    exact hF'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected hmem h hz1
  · exfalso
    have h1 : F '' ball 0 ρ ∈ 𝓝 (F 0) := h (image_mem_map (ball_mem_nhds _ hρ))
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨w, hw, hwA⟩ := exists_basin_near hG h0 hr
    obtain ⟨z, hz1, rfl⟩ := hr' hw
    exact (hG.zero_iff _).1 (hz z hz1) hwA

private lemma limit_zero_mem (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {n : ℕ → ℕ} {x : ℕ → ℂ}
    {s : ℕ → ℝ} (hx : ∀ j, x j ∈ juliaSet P)
    {F : ℂ → ℂ} (h : TendstoLocallyUniformlyOn (fun j => rs P (n j) (x j) (s j)) F atTop
      (ball 0 1)) : F 0 ∈ juliaSet P := by
  have h1 := h.tendsto_at (mem_ball_self one_pos)
  refine isClosed_julia.mem_of_tendsto h1 (Eventually.of_forall fun j => ?_)
  rw [rs_zero]; exact (julia_evn_iff hP hG _ _).2 (hx j)

/-- Uniform decay of the maxima at Julia points. -/
private lemma gmax_decay (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ x ∈ juliaSet P, ∀ s, 0 < s → s ≤ 1 →
      gmax G x (s / Λ) ≤ ε * gmax G x s := by
  obtain ⟨C, hC1, hC⟩ := exists_normalised hP hG 1
  obtain ⟨R, hR1, hR⟩ := green_bdd hG C
  have huc := (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous
    hG.cont.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  set Λ : ℝ := max 2 (4 * R / δ) with hΛ
  have hΛ2 : 2 ≤ Λ := le_max_left _ _
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨Λ, by linarith, fun x hx s hs hs1 => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := hC x hx s hs hs1
  have hd0 : (0 : ℝ) < (P.natDegree : ℝ) ^ n := pow_pos (by linarith [degree_two hP]) _
  have hb : ∀ z ∈ closedBall (0 : ℂ) 1, rs P n x s z ∈ closedBall (0 : ℂ) R := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    refine hR _ ((green_rs_le hG n x hs.le hz).trans ?_)
    rwa [mul_one]
  obtain ⟨z, hz, h⟩ := exists_green_rs hG n x hs (r := 1 / Λ) (by positivity)
  rw [mul_one_div] at h
  have hz1 : ‖z‖ < 1 := by
    refine hz.trans_lt ((div_lt_one hΛ0).2 (by linarith))
  have h2 : dist (rs P n x s z) (rs P n x s 0) ≤ 2 * R / 1 * dist z 0 := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (rs_differentiable _ _ _).differentiableOn
      (fun w hw => ?_) (mem_ball_zero_iff.2 hz1)
    have h3 := hb w (ball_subset_closedBall hw)
    have h4 := hb 0 (mem_closedBall_self zero_le_one)
    rw [mem_closedBall_zero_iff] at h3 h4
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have h3 : dist (rs P n x s z) (rs P n x s 0) < δ := by
    refine h2.trans_lt ?_
    rw [div_one, dist_zero_right]
    have h5 : 4 * R / δ ≤ Λ := le_max_right _ _
    rw [div_le_iff₀ hδ] at h5
    have h6 : ‖z‖ * Λ ≤ 1 := by rwa [le_div_iff₀ hΛ0] at hz
    have h7 : 4 * R * ‖z‖ ≤ δ := by
      calc 4 * R * ‖z‖ ≤ Λ * δ * ‖z‖ := by gcongr
        _ = (‖z‖ * Λ) * δ := by ring
        _ ≤ 1 * δ := by gcongr
        _ = δ := one_mul _
    nlinarith [norm_nonneg z]
  have h4 := hδ' _ (hb z (mem_closedBall_zero_iff.2 hz1.le)) _
    (hb 0 (mem_closedBall_self zero_le_one)) h3
  have h5 : G (rs P n x s 0) = 0 := by
    rw [rs_zero]; exact julia_green hG ((julia_evn_iff hP hG n x).2 hx)
  rw [h5, Real.dist_eq, sub_zero, h] at h4
  have h6 := (le_abs_self _).trans h4.le
  have h7 : (P.natDegree : ℝ) ^ n * gmax G x (s / Λ) ≤
      (P.natDegree : ℝ) ^ n * (ε * gmax G x s) := by
    calc _ ≤ ε := h6
      _ ≤ ε * ((P.natDegree : ℝ) ^ n * gmax G x s) := le_mul_of_one_le_right hε.le hn1
      _ = _ := by ring
  exact le_of_mul_le_mul_left h7 hd0

private lemma doubling_iter {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ x ∈ juliaSet P, ∀ s, 0 < s → s ≤ 1 → gmax G x s ≤ C * gmax G x (s / 2))
    {x : ℂ} (hx : x ∈ juliaSet P) (k : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    gmax G x s ≤ C ^ k * gmax G x (s / 2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    have h1 := hC x hx (s / 2 ^ k) (by positivity)
      ((div_le_self hs.le (one_le_pow₀ (by norm_num))).trans hs1)
    calc C ^ k * gmax G x (s / 2 ^ k) ≤ C ^ k * (C * gmax G x (s / 2 ^ k / 2)) := by gcongr
      _ = _ := by rw [pow_succ, pow_succ, div_div]; ring

end

/-! ### Harnack chains along John arcs -/

section

/-- A continuous real function varies on a connected set by at most the sum of its variations on
the pieces of a finite cover. -/
private lemma cover_var {α ι : Type*} [TopologicalSpace α] {E : Set α} (hE : IsPreconnected E)
    {u : α → ℝ} (hu : ContinuousOn u E) (I : Finset ι) (S : ι → Set α)
    (hcov : ∀ e ∈ E, ∃ i ∈ I, e ∈ S i) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i ∈ I, ∀ p ∈ E, p ∈ S i → ∀ q ∈ E, q ∈ S i → |u p - u q| ≤ L)
    {a b : α} (ha : a ∈ E) (hb : b ∈ E) : |u a - u b| ≤ I.card * L := by
  have key : ∀ a ∈ E, ∀ b ∈ E, u a ≤ u b → u b - u a ≤ I.card * L := by
    intro a ha b hb hab
    have h1 : Icc (u a) (u b) ⊆ ⋃ i ∈ I, u '' (E ∩ S i) := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := (hE.image u hu).ordConnected.out (mem_image_of_mem u ha)
        (mem_image_of_mem u hb) hy
      obtain ⟨i, hi, hei⟩ := hcov e he
      exact mem_iUnion₂.2 ⟨i, hi, mem_image_of_mem u ⟨he, hei⟩⟩
    have h2 : ∀ i ∈ I, MeasureTheory.volume (u '' (E ∩ S i)) ≤ ENNReal.ofReal L := by
      intro i hi
      refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (h i hi p hp.1 hp.2 q hq.1 hq.2)
    have h3 : ENNReal.ofReal (u b - u a) ≤ ENNReal.ofReal (I.card * L) := by
      rw [← Real.volume_Icc]
      calc _ ≤ _ := MeasureTheory.measure_mono h1
        _ ≤ ∑ i ∈ I, MeasureTheory.volume (u '' (E ∩ S i)) :=
          MeasureTheory.measure_biUnion_finset_le _ _
        _ ≤ ∑ _i ∈ I, ENNReal.ofReal L := Finset.sum_le_sum h2
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rcases le_total (u a) (u b) with hab | hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]; exact key a ha b hb hab
  · rw [abs_of_nonneg (sub_nonneg.2 hab)]; exact key b hb a ha hab

/-- A finite net of the closed unit disc. -/
private lemma exists_net {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ t ∈ T, dist z t < r := by
  obtain ⟨t, -, ht, h⟩ := (isCompact_closedBall (0 : ℂ) 1).finite_cover_balls hr
  refine ⟨ht.toFinset, fun z hz => ?_⟩
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (h (mem_closedBall_zero_iff.2 hz))
  exact ⟨i, ht.mem_toFinset.2 hi, hzi⟩

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

private lemma log_harnack (hG : IsGreen P G) {p q : ℂ} (hp : p ∈ basinOfInfinity P)
    (hq : dist q p ≤ infDist p (juliaSet P) / 2) :
    q ∈ basinOfInfinity P ∧ |Real.log (G q) - Real.log (G p)| ≤ Real.log 5 := by
  have hp0 := (hG.pos_iff p).2 hp
  have h := harnack hG (ball_subset_basin hG hp le_rfl) hq
  have hq0 : 0 < G q := by linarith [h.2]
  refine ⟨(hG.pos_iff q).1 hq0, abs_le.2 ⟨?_, ?_⟩⟩
  · have := Real.log_le_log hp0 h.2
    rw [Real.log_mul (by norm_num) hq0.ne'] at this; linarith
  · have := Real.log_le_log hq0 h.1
    rw [Real.log_mul (by norm_num) hp0.ne'] at this; linarith

/-- The John condition with the constant `ε`, without injectivity of the arcs. -/
private def JohnWith (P : Polynomial ℂ) (ε : ℝ) : Prop :=
  ∀ z₁ ∈ basinOfInfinity P, ∃ γ : ℝ → ℂ, ContinuousOn γ (Ici 0) ∧
    γ 0 = z₁ ∧ (∀ t, 0 ≤ t → γ t ∈ basinOfInfinity P) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop ∧
    ∀ t, 0 ≤ t → ε * ‖γ t - z₁‖ ≤ infDist (γ t) (juliaSet P)

private lemma exists_johnWith (h : IsJohnDomainAtInfinity (basinOfInfinity P)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ JohnWith P ε := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun z hz => ?_⟩
  obtain ⟨γ, h1, -, h2, h3, h4, h5⟩ := h z hz
  refine ⟨γ, h1, h2, h3, h4, fun t ht => le_trans ?_ (h5 t ht)⟩
  gcongr; exact min_le_left _ _

/-- Harnack chains along John arcs. -/
private lemma harnack_chain (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {ε : ℝ} (hε : 0 < ε)
    (hJ : JohnWith P ε) : ∃ L : ℝ, 0 < L ∧ ∀ z ∈ basinOfInfinity P, ∀ k : ℕ,
      ∃ p ∈ basinOfInfinity P, dist p z = 2 ^ k * infDist z (juliaSet P) ∧
        ε * (2 ^ k * infDist z (juliaSet P)) ≤ infDist p (juliaSet P) ∧
        |Real.log (G p) - Real.log (G z)| ≤ L * (k + 1) := by
  obtain ⟨T, hT⟩ := exists_net (r := ε / 8) (by positivity)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨2 * Real.log 5 * (T.card + 1), by positivity, fun z hz k => ?_⟩
  set δ := infDist z (juliaSet P) with hδ
  have hδ0 : 0 < δ := infDist_julia_pos hP hG fun h => julia_notMem hG h hz
  set r := 2 ^ k * δ with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨γ, hγc, hγ0, hγA, hγt, hγJ⟩ := hJ z hz
  -- the first time at distance `r`
  set Z : Set ℝ := Ici 0 ∩ (fun t => dist (γ t) z) ⁻¹' Ici r with hZ
  have hdc : ContinuousOn (fun t => dist (γ t) z) (Ici 0) := by fun_prop
  have hZc : IsClosed Z := hdc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hZne : Z.Nonempty := by
    obtain ⟨t, ht, ht0⟩ := ((hγt.eventually_ge_atTop (r + ‖z‖)).and (eventually_ge_atTop 0)).exists
    refine ⟨t, ht0, ?_⟩
    change r ≤ dist (γ t) z
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le (γ t) z]
  have hZb : BddBelow Z := ⟨0, fun t ht => ht.1⟩
  set t₀ := sInf Z with ht₀
  have ht₀Z : t₀ ∈ Z := hZc.csInf_mem hZne hZb
  have ht₀0 : 0 ≤ t₀ := ht₀Z.1
  have hlt : ∀ t, 0 ≤ t → t < t₀ → dist (γ t) z < r := by
    intro t ht h
    by_contra h'
    exact absurd (csInf_le hZb ⟨ht, not_lt.1 h'⟩) (not_le.2 h)
  have hEdist : ∀ t ∈ Icc 0 t₀, dist (γ t) z ≤ r := by
    have h1 : Icc (0 : ℝ) t₀ ∩ (fun t => dist (γ t) z) ⁻¹' Iic r = Icc 0 t₀ := by
      rcases ht₀0.eq_or_lt with h0 | h0
      · refine inter_eq_left.2 fun t ht => ?_
        have : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
        rw [this]; simp [hγ0, hr0.le]
      · have h2 : IsClosed (Icc (0 : ℝ) t₀ ∩ (fun t => dist (γ t) z) ⁻¹' Iic r) :=
          (hdc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        refine subset_antisymm inter_subset_left ?_
        intro t ht
        rw [← closure_Ico h0.ne] at ht
        have h3 : Ico 0 t₀ ⊆ Icc (0 : ℝ) t₀ ∩ (fun t => dist (γ t) z) ⁻¹' Iic r :=
          fun t ht => ⟨Ico_subset_Icc_self ht, (hlt t ht.1 ht.2).le⟩
        exact closure_minimal h3 h2 ht
    intro t ht
    rw [← h1] at ht; exact ht.2
  have hdt₀ : dist (γ t₀) z = r := le_antisymm (hEdist t₀ ⟨ht₀0, le_rfl⟩) ht₀Z.2
  have hin : ∀ t ∈ Icc 0 t₀, ε * dist (γ t) z ≤ infDist (γ t) (juliaSet P) := fun t ht => by
    rw [dist_eq_norm]; exact hγJ t ht.1
  refine ⟨γ t₀, hγA t₀ ht₀0, hdt₀, ?_, ?_⟩
  · have := hin t₀ ⟨ht₀0, le_rfl⟩
    rwa [hdt₀] at this
  -- the cover
  set S : Option (ℕ × ℂ) → Set ℂ := fun o => match o with
    | none => closedBall z (δ / 2)
    | some (j, t) =>
      {e | 2 ^ j * δ / 2 ≤ dist e z ∧ dist ((e - z) / ((2 ^ j * δ : ℝ) : ℂ)) t < ε / 8}
    with hS
  have hcv := cover_var (E := γ '' Icc 0 t₀) (u := fun e => Real.log (G e))
    ((convex_Icc 0 t₀).isPreconnected.image γ (hγc.mono Icc_subset_Ici_self))
    (by
      refine ContinuousOn.log hG.cont.continuousOn ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ((hG.pos_iff _).2 (hγA t ht.1)).ne')
    (Finset.insertNone (Finset.range (k + 1) ×ˢ T)) S
    (by
      rintro _ ⟨t, ht, rfl⟩
      by_cases h1 : dist (γ t) z ≤ δ / 2
      · exact ⟨none, by simp, h1⟩
      push Not at h1
      -- the annulus
      have h2 : ∃ j : ℕ, dist (γ t) z ≤ 2 ^ j * δ := ⟨k, hEdist t ht⟩
      classical
      have h3 := Nat.find_spec h2
      have h4 : Nat.find h2 ≤ k := Nat.find_min' h2 (hEdist t ht)
      have h5 : 2 ^ (Nat.find h2) * δ / 2 ≤ dist (γ t) z := by
        rcases h : Nat.find h2 with _ | i
        · rw [pow_zero, one_mul]; exact h1.le
        · have := Nat.find_min h2 (m := i) (by omega)
          push Not at this
          rw [pow_succ]; linarith
      set j := Nat.find h2
      have hj0 : (0 : ℝ) < 2 ^ j * δ := by positivity
      obtain ⟨u, hu, hu'⟩ := hT ((γ t - z) / ((2 ^ j * δ : ℝ) : ℂ)) (by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj0, div_le_one hj0,
          ← dist_eq_norm]; exact h3)
      exact ⟨some (j, u), by simp [hu]; omega, h5, hu'⟩)
    (L := 2 * Real.log 5) (by positivity)
    (by
      rintro (_ | ⟨j, u⟩) - _ ⟨t, ht, rfl⟩ hp _ ⟨t', ht', rfl⟩ hq
      · have h1 := (log_harnack hG hz hp).2
        have h2 := (log_harnack hG hz hq).2
        rw [abs_sub_comm] at h2
        have := abs_sub_le (Real.log (G (γ t))) (Real.log (G z)) (Real.log (G (γ t')))
        linarith
      · have hj0 : (0 : ℝ) < 2 ^ j * δ := by positivity
        have h1 : dist (γ t') (γ t) ≤ infDist (γ t) (juliaSet P) / 2 := by
          have h2 := dist_triangle_right ((γ t' - z) / ((2 ^ j * δ : ℝ) : ℂ))
            ((γ t - z) / ((2 ^ j * δ : ℝ) : ℂ)) u
          rw [dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hj0, div_le_iff₀ hj0, sub_sub_sub_cancel_right, ← dist_eq_norm] at h2
          have h3 : dist (γ t') (γ t) ≤ ε / 4 * (2 ^ j * δ) := by
            refine h2.trans ?_
            gcongr; linarith [hp.2, hq.2]
          have h4 := hin t ht
          have h5 : ε * (2 ^ j * δ / 2) ≤ ε * dist (γ t) z := by gcongr; exact hp.1
          linarith
        have h2 := (log_harnack hG (hγA t ht.1) h1).2
        rw [abs_sub_comm] at h2
        linarith)
    (mem_image_of_mem γ (right_mem_Icc.2 ht₀0)) (by
      have := mem_image_of_mem γ (left_mem_Icc.2 ht₀0)
      rwa [hγ0] at this)
  refine hcv.trans ?_
  rw [Finset.card_insertNone, Finset.card_product, Finset.card_range]
  push_cast
  have hT0 : (0 : ℝ) ≤ T.card := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  nlinarith [mul_nonneg hk0 hlog5.le]

end

/-! ### John domains have doubling maxima -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

private lemma exists_nearest (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (z : ℂ) :
    ∃ w ∈ juliaSet P, infDist z (juliaSet P) = dist z w :=
  (isCompact_julia hG).exists_infDist_eq_dist (nonempty_julia hP hG) z

/-- A Carleson type estimate: near a Julia point the Green function is controlled by its values at
points that are far from the Julia set relative to the scale. -/
private lemma carleson (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {ε : ℝ} (hε : 0 < ε)
    (hJ : JohnWith P ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ juliaSet P, ∀ s, 0 < s → s ≤ 1 / 2 →
      ∃ p ∈ basinOfInfinity P, dist p x ≤ 4 * s ∧ ε * s ≤ infDist p (juliaSet P) ∧
        gmax G x s ≤ C * G p := by
  obtain ⟨L, hL, hchain⟩ := harnack_chain hP hG hε hJ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Real.exp L) (one_lt_two (α := ℝ))
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := Real.one_lt_exp_iff.2 hL
    rw [pow_zero] at hm; linarith
  obtain ⟨Λ, hΛ1, hΛ⟩ := gmax_decay hP hG (ε := 1 / (2 * 2 ^ m)) (by positivity)
  set q : ℝ := 2 * (Λ + 1) with hq
  have hq0 : 0 < q := by positivity
  clear_value q
  refine ⟨(4 * q) ^ m, one_le_pow₀ (by rw [hq]; linarith), fun x hx s hs hs1 => ?_⟩
  -- fat points
  set Φ : Set ℂ := closedBall x (4 * s) ∩ {p | ε * s ≤ infDist p (juliaSet P)} with hΦ
  have hΦc : IsCompact Φ := (isCompact_closedBall x (4 * s)).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _))
  have hfat : ∀ z ∈ basinOfInfinity P, dist z x ≤ 2 * s → ∃ k : ℕ, ∃ p ∈ Φ,
      p ∈ basinOfInfinity P ∧ 2 ^ k * infDist z (juliaSet P) ≤ 2 * s ∧
        Real.log (G z) ≤ Real.log (G p) + L * (k + 1) := by
    intro z hz hzx
    set δ := infDist z (juliaSet P) with hδ
    have hδ0 : 0 < δ := infDist_julia_pos hP hG fun h => julia_notMem hG h hz
    have hδx : δ ≤ dist z x := infDist_le_dist_of_mem hx
    have hk : ∃ k : ℕ, s ≤ 2 ^ k * δ ∧ 2 ^ k * δ ≤ 2 * s := by
      rcases le_or_gt s δ with h | h
      · exact ⟨0, by simpa using h, by simpa using hδx.trans hzx⟩
      · obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := s / δ) (y := 2)
          ((one_le_div hδ0).2 h.le) one_lt_two
        rw [le_div_iff₀ hδ0] at h1
        rw [div_lt_iff₀ hδ0] at h2
        exact ⟨n + 1, h2.le, by rw [pow_succ]; linarith⟩
    obtain ⟨k, hk1, hk2⟩ := hk
    obtain ⟨p, hpA, hp1, hp2, hp3⟩ := hchain z hz k
    refine ⟨k, p, ⟨?_, ?_⟩, hpA, hk2, ?_⟩
    · rw [mem_closedBall]
      have := dist_triangle p z x
      rw [hp1] at this; linarith
    · exact le_trans (by gcongr) hp2
    · have := (abs_le.1 hp3).1; linarith
  obtain ⟨z₁, hz₁, hz₁A⟩ := exists_basin_near hG hx hs
  obtain ⟨-, p₁, hp₁, hp₁A, -, -⟩ := hfat z₁ hz₁A (by linarith [mem_ball.1 hz₁])
  obtain ⟨p, hp, hpmax⟩ := hΦc.exists_isMaxOn ⟨p₁, hp₁⟩ hG.cont.continuousOn
  have hB0 : 0 < G p := ((hG.pos_iff _).2 hp₁A).trans_le (hpmax hp₁)
  refine ⟨p, (hG.pos_iff _).1 hB0, hp.1, hp.2, ?_⟩
  -- the basic estimate
  have hstar : ∀ z ∈ basinOfInfinity P, dist z x ≤ 2 * s →
      (infDist z (juliaSet P)) ^ m * G z ≤ (4 * s) ^ m * G p := by
    intro z hz hzx
    obtain ⟨k, p', hp', hp'A, hk, hlog⟩ := hfat z hz hzx
    have hδ0 : 0 < infDist z (juliaSet P) :=
      infDist_julia_pos hP hG fun h => julia_notMem hG h hz
    have hz0 := (hG.pos_iff z).2 hz
    have hp'0 := (hG.pos_iff p').2 hp'A
    have h1 : G z ≤ G p' * Real.exp L ^ (k + 1) := by
      rw [← Real.log_le_log_iff hz0 (by positivity), Real.log_mul hp'0.ne' (by positivity),
        Real.log_pow, Real.log_exp]
      push_cast; linarith
    have h2 : G z ≤ G p * (2 ^ m) ^ (k + 1) := by
      refine h1.trans ?_
      have : G p' ≤ G p := hpmax hp'
      gcongr
    calc (infDist z (juliaSet P)) ^ m * G z
        ≤ (infDist z (juliaSet P)) ^ m * (G p * (2 ^ m) ^ (k + 1)) := by gcongr
      _ = (2 * (2 ^ k * infDist z (juliaSet P))) ^ m * G p := by
        rw [← pow_mul, mul_comm m, pow_mul, pow_succ, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ (4 * s) ^ m * G p := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) m) hB0.le
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀, hz₀'⟩ := exists_gmax hG x hs.le
  rw [← hz₀'] at hcon
  obtain ⟨z, hz, hzmax⟩ := (isCompact_closedBall x (2 * s)).exists_isMaxOn
    ⟨x, mem_closedBall_self (by positivity)⟩
    (f := fun z => G z * (2 * s - dist z x) ^ m)
    (by have := hG.cont; fun_prop)
  rw [mem_closedBall] at hz
  set D := 2 * s - dist z x with hD
  have h1 : G z₀ * s ^ m ≤ G z * D ^ m := by
    refine le_trans ?_ (hzmax (mem_closedBall.2 (by linarith : dist z₀ x ≤ 2 * s)))
    have := hG.nonneg z₀
    change _ ≤ G z₀ * (2 * s - dist z₀ x) ^ m
    gcongr; linarith
  have h2 : (4 * q) ^ m * G p * s ^ m < G z * D ^ m := lt_of_lt_of_le (by gcongr) h1
  have hD0 : 0 < D := by
    rcases (sub_nonneg.2 hz).eq_or_lt with h | h
    · rw [hD, ← h, zero_pow hm0, mul_zero] at h2
      exact absurd h2 (not_lt.2 (by positivity))
    · exact h
  have hGz : 0 < G z := by
    by_contra h
    have h' : G z = 0 := le_antisymm (not_lt.1 h) (hG.nonneg z)
    rw [h', zero_mul] at h2
    exact absurd h2 (not_lt.2 (by positivity))
  have hzA := (hG.pos_iff z).1 hGz
  set δ := infDist z (juliaSet P) with hδ
  have hδ0 : 0 < δ := infDist_julia_pos hP hG fun h => julia_notMem hG h hzA
  have h3 := hstar z hzA hz
  have h4 : q * δ < D := by
    have h5 : (q * δ) ^ m * (4 ^ m * G p * s ^ m) < D ^ m * (4 ^ m * G p * s ^ m) := by
      calc (q * δ) ^ m * (4 ^ m * G p * s ^ m) = δ ^ m * ((4 * q) ^ m * G p * s ^ m) := by
            rw [mul_pow, mul_pow]; ring
        _ < δ ^ m * (G z * D ^ m) := by gcongr
        _ = (δ ^ m * G z) * D ^ m := by ring
        _ ≤ ((4 * s) ^ m * G p) * D ^ m := by gcongr
        _ = _ := by rw [mul_pow]; ring
    have h6 := lt_of_mul_lt_mul_right h5 (by positivity)
    exact lt_of_pow_lt_pow_left₀ m hD0.le h6
  obtain ⟨w, hw, hzw⟩ := exists_nearest hP hG z
  have hΛ0 : 0 < Λ := by linarith
  have hΛδ : Λ * δ ≤ 1 := by
    have : D ≤ 2 * s := by rw [hD]; linarith [dist_nonneg (x := z) (y := x)]
    rw [hq] at h4
    have : 0 < Λ * δ := by positivity
    linarith
  have h5 := hΛ w hw (Λ * δ) (by positivity) hΛδ
  rw [mul_div_cancel_left₀ _ hΛ0.ne'] at h5
  obtain ⟨z', hz', hz'G⟩ := exists_gmax hG w (s := Λ * δ) (by positivity)
  have h6 : G z ≤ 1 / (2 * 2 ^ m) * G z' := by
    rw [hz'G]; exact (le_gmax hG hzw.symm.le).trans h5
  have h7 : dist z' z ≤ (Λ + 1) * δ := by
    have := dist_triangle_right z' z w
    rw [← hzw] at this; linarith
  rw [hq] at h4
  have h8 : dist z' x ≤ 2 * s - D / 2 := by
    have := dist_triangle z' z x
    linarith
  have h9 : G z' * (2 * s - dist z' x) ^ m ≤ G z * D ^ m :=
    hzmax (mem_closedBall.2 (by linarith))
  have h10 : G z' * (D / 2) ^ m ≤ G z * D ^ m := by
    refine le_trans ?_ h9
    have := hG.nonneg z'
    gcongr; linarith
  have h11 : 2 * (G z * D ^ m) ≤ G z' * (D / 2) ^ m := by
    have h12 : 2 * 2 ^ m * G z ≤ G z' := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h6; linarith
    calc 2 * (G z * D ^ m) = (2 * 2 ^ m * G z) * (D / 2) ^ m := by rw [div_pow]; field_simp
      _ ≤ _ := by gcongr
  have : 0 < G z * D ^ m := by positivity
  linarith

/-- Among boundedly many consecutive scales, at least one is doubling. -/
private lemma weak_doubling (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {ε : ℝ} (hε : 0 < ε)
    (hJ : JohnWith P ε) : ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ juliaSet P, ∀ s, 0 < s →
      2 ^ m * s ≤ 1 / 2 → ∃ k < m, gmax G x (2 ^ (k + 1) * s) ≤ C * gmax G x (2 ^ k * s) := by
  obtain ⟨L, hL, hchain⟩ := harnack_chain hP hG hε hJ
  obtain ⟨C₁, hC₁, hcarl⟩ := carleson hP hG hε hJ
  obtain ⟨T, hT⟩ := exists_net (r := ε / 32) (by positivity)
  set I := T.card with hI
  obtain ⟨Y, hY⟩ := exists_nat_ge (max 1 (2 * 2 ^ (3 * I) / ε))
  set L₁ : ℝ := L * (Y + 1) with hL₁
  have hL₁0 : 0 < L₁ := by positivity
  refine ⟨3 * I + 1, C₁ * Real.exp (2 * L₁ + 2), by positivity, fun x hx s hs hs1 => ?_⟩
  by_contra hcon
  push Not at hcon
  set S := 2 ^ (3 * I) * s with hS
  have hS0 : 0 < S := by positivity
  have hS1 : S ≤ 1 / 2 := by
    rw [pow_succ] at hs1
    have : 2 ^ (3 * I) * s ≤ 2 ^ (3 * I) * 2 * s := by nlinarith
    linarith
  -- fat points at the scales `8 ^ i`
  have hex : ∀ i : ℕ, i ≤ I → ∃ p ∈ basinOfInfinity P, ∃ Q ∈ basinOfInfinity P,
      gmax G x (2 ^ (3 * i) * s) ≤ C₁ * G p ∧ dist p x ≤ 4 * (2 ^ (3 * i) * s) ∧
      dist Q x ≤ 8 * S ∧ ε * S ≤ infDist Q (juliaSet P) ∧
      |Real.log (G Q) - Real.log (G p)| ≤ L₁ := by
    intro i hi
    set σ := 2 ^ (3 * i) * s with hσ
    have hσ0 : 0 < σ := by positivity
    have hσS : σ ≤ S := by
      rw [hσ, hS]; gcongr; norm_num
    obtain ⟨p, hpA, hp1, hp2, hp3⟩ := hcarl x hx σ hσ0 (hσS.trans hS1)
    set δ := infDist p (juliaSet P) with hδ
    have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hp2
    have hδx : δ ≤ dist p x := infDist_le_dist_of_mem hx
    have hk : ∃ k : ℕ, S ≤ 2 ^ k * δ ∧ 2 ^ k * δ ≤ 4 * S ∧ k ≤ Y := by
      rcases le_or_gt S δ with h | h
      · exact ⟨0, by simpa using h, by rw [pow_zero, one_mul]; linarith, Nat.zero_le _⟩
      · obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := S / δ) (y := 2)
          ((one_le_div hδ0).2 h.le) one_lt_two
        rw [le_div_iff₀ hδ0] at h1
        rw [div_lt_iff₀ hδ0] at h2
        refine ⟨n + 1, h2.le, by rw [pow_succ]; linarith, ?_⟩
        have h3 : (2 : ℝ) ^ (n + 1) ≤ 2 * 2 ^ (3 * I) / ε := by
          rw [le_div_iff₀ hε]
          have h4 : 2 ^ (n + 1) * (ε * s) ≤ 2 * (2 ^ (3 * I) * s) := by
            have h5 : ε * s ≤ δ := by
              refine le_trans ?_ hp2
              gcongr
              exact le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))
            calc 2 ^ (n + 1) * (ε * s) ≤ 2 ^ (n + 1) * δ := by gcongr
              _ ≤ 2 * S := by rw [pow_succ]; linarith
          have h6 : 2 ^ (n + 1) * ε * s ≤ 2 * 2 ^ (3 * I) * s := by linarith
          exact le_of_mul_le_mul_right h6 hs
        have h4 : ((n + 1 : ℕ) : ℝ) ≤ Y := by
          have h5 : ((n + 1 : ℕ) : ℝ) < 2 ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self
          exact h5.le.trans (h3.trans ((le_max_right _ _).trans hY))
        exact_mod_cast h4
    obtain ⟨k, hk1, hk2, hk3⟩ := hk
    obtain ⟨Q, hQA, hQ1, hQ2, hQ3⟩ := hchain p hpA k
    refine ⟨p, hpA, Q, hQA, hp3, hp1, ?_, le_trans (by gcongr) hQ2, hQ3.trans ?_⟩
    · have := dist_triangle Q p x
      rw [hQ1] at this; linarith
    · rw [hL₁]; gcongr
  choose! p hpA Q hQA hp1 hp2 hQ1 hQ2 hQ3 using hex
  have hstep : ∀ i, i < I → Real.log (G (Q i)) + 2 ≤ Real.log (G (Q (i + 1))) := by
    intro i hi
    have h1 := hcon (3 * i + 2) (by omega)
    have h2 := hp1 (i + 1) (by omega)
    have h3 : G (p i) ≤ gmax G x (2 ^ (3 * i + 2) * s) := by
      refine le_gmax hG ((hp2 i hi.le).trans ?_)
      rw [pow_add]; linarith
    have h4 : 3 * (i + 1) = 3 * i + 2 + 1 := by ring
    rw [h4] at h2
    have hpi := (hG.pos_iff _).2 (hpA i hi.le)
    have hpi1 := (hG.pos_iff _).2 (hpA (i + 1) hi)
    have h5 : C₁ * (Real.exp (2 * L₁ + 2) * G (p i)) ≤ C₁ * G (p (i + 1)) := by
      calc C₁ * (Real.exp (2 * L₁ + 2) * G (p i))
          ≤ C₁ * Real.exp (2 * L₁ + 2) * gmax G x (2 ^ (3 * i + 2) * s) := by
            rw [mul_assoc]; gcongr
        _ ≤ _ := h1.le
        _ ≤ _ := h2
    have h6 := le_of_mul_le_mul_left h5 (by linarith)
    have h7 := Real.log_le_log (by positivity) h6
    rw [Real.log_mul (by positivity) hpi.ne', Real.log_exp] at h7
    have h8 := (abs_le.1 (hQ3 i hi.le)).2
    have h9 := (abs_le.1 (hQ3 (i + 1) hi)).1
    linarith
  have hmono : ∀ j, j ≤ I → ∀ i < j, Real.log (G (Q i)) + 2 ≤ Real.log (G (Q j)) := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have h1 := hstep j (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · linarith [ih (by omega) i h]
      · rw [h]; exact h1
  -- pigeonhole
  have hnet : ∀ i ∈ Finset.range (I + 1), ∃ t ∈ T,
      dist ((Q i - x) / ((8 * S : ℝ) : ℂ)) t < ε / 32 := by
    intro i hi
    refine hT _ ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity), ← dist_eq_norm]
    exact hQ1 i (by simpa [Nat.lt_succ_iff] using hi)
  choose! t htT ht using hnet
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (I + 1)) (t := T) (by simp [hI]) (f := t) htT
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hj' : j ≤ I := by simpa [Nat.lt_succ_iff] using hj
  have hi' : i ≤ I := by omega
  have h1 := ht i hi
  have h2 := ht j hj
  rw [← heq] at h2
  have h3 := dist_triangle_right ((Q j - x) / ((8 * S : ℝ) : ℂ))
    ((Q i - x) / ((8 * S : ℝ) : ℂ)) (t i)
  have h8S : (0 : ℝ) < 8 * S := by positivity
  rw [dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h8S, div_le_iff₀ h8S, sub_sub_sub_cancel_right, ← dist_eq_norm] at h3
  have h4 : dist (Q j) (Q i) ≤ infDist (Q i) (juliaSet P) / 2 := by
    have h5 := hQ2 i hi'
    have h6 : dist (Q j) (Q i) ≤ (ε / 16) * (8 * S) := by
      refine h3.trans ?_
      gcongr; linarith
    linarith
  have h5 := (log_harnack hG (hQA i hi') h4).2
  have h6 := hmono j hj' i hlt
  have h7 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h8 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h8]; nlinarith
  linarith [le_abs_self (Real.log (G (Q j)) - Real.log (G (Q i)))]

/-- If the basin of infinity is a John domain, then the maxima of the Green function are
doubling. -/
private theorem doubling_of_john (hP : 2 ≤ P.natDegree) (hG : IsGreen P G)
    (h : IsJohnDomainAtInfinity (basinOfInfinity P)) : Doubling P G := by
  obtain ⟨ε, hε, -, hJ⟩ := exists_johnWith h
  obtain ⟨m, C', hC', hwd⟩ := weak_doubling hP hG hε hJ
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_normalised hP hG 1
  obtain ⟨B, hB0, hB⟩ := gmax_upper hG 1
  obtain ⟨c, hc, hc'⟩ := gmax_lower hG (s := 1 / (4 * 2 ^ m)) (by positivity)
  by_contra hcon
  rw [Doubling] at hcon
  push Not at hcon
  choose x hx s hs hs1 hlt using fun j : ℕ => hcon ((j : ℝ) + 1) (by
    have : (0 : ℝ) ≤ j := by positivity
    linarith)
  -- the scales are small
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (B / c)
  have hsmall : ∀ j, j₀ ≤ j → 2 ^ m * s j ≤ 1 / 2 := by
    intro j hj
    by_contra h
    push Not at h
    have h1 : 1 / (4 * 2 ^ m) ≤ s j / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : c ≤ gmax G (x j) (s j / 2) :=
      (hc' _ (hx j)).trans (gmax_mono hG _ (by positivity) h1)
    have h3 : gmax G (x j) (s j) ≤ B :=
      gmax_le hG (hs j).le fun z hz => hB _ (hx j) z (hz.trans (hs1 j))
    have h4 : B < (j + 1) * c := by
      rw [div_lt_iff₀ hc] at hj₀
      have : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith
    have h5 : ((j : ℝ) + 1) * c ≤ (j + 1) * gmax G (x j) (s j / 2) := by gcongr
    linarith [hlt j]
  choose k hkm hk using fun j : ℕ => hwd _ (hx (j₀ + j)) _ (hs (j₀ + j)) (hsmall _ (by omega))
  set T : ℕ → ℝ := fun j => 2 ^ (k j + 1) * s (j₀ + j) with hT
  have hT0 : ∀ j, 0 < T j := fun j => by have := hs (j₀ + j); positivity
  have hT1 : ∀ j, T j ≤ 1 := by
    intro j
    refine le_trans ?_ ((hsmall (j₀ + j) (by omega)).trans (by norm_num))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hkm j)) (hs _).le
  choose n hn1 hn2 using fun j => hC₀ _ (hx (j₀ + j)) (T j) (hT0 j) (hT1 j)
  obtain ⟨φ, hφ, F, hF, hlim⟩ := rs_subseq hG n (fun j => x (j₀ + j)) T (C := C₀) (by
    intro j z hz
    refine (green_rs_le hG _ _ (hT0 j).le (mem_ball_zero_iff.1 hz).le).trans ?_
    rw [mul_one]; exact hn2 j)
  have hF0 : F 0 ∈ juliaSet P := limit_zero_mem hP hG (fun j => hx (j₀ + φ j)) hlim
  -- values of the limit at a maximum point
  choose z hz hzG using fun j => exists_green_rs hG (n (φ j)) (x (j₀ + φ j)) (hT0 (φ j))
    (r := 1 / 2) (by norm_num)
  obtain ⟨a, ha, ψ, hψ, hza⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).tendsto_subseq
    (fun j => mem_closedBall_zero_iff.2 (hz j))
  have ha1 : a ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ha
  have h1 : 1 / C' ≤ G (F a) := by
    have h2 := (hG.cont.tendsto _).comp (lim_comp (F := fun j => rs P (n (φ (ψ j)))
      (x (j₀ + φ (ψ j))) (T (φ (ψ j)))) hF (lim_subseq hlim hψ) ha1 hza)
    refine ge_of_tendsto' h2 fun j => ?_
    simp only [Function.comp, hzG]
    set i := φ (ψ j)
    have h3 := hk i
    have h4 : T i * (1 / 2) = 2 ^ (k i) * s (j₀ + i) := by simp only [hT]; rw [pow_succ]; ring
    rw [h4, div_le_iff₀ hC']
    have h5 := hn1 i
    calc (1 : ℝ) ≤ _ := h5
      _ ≤ (P.natDegree : ℝ) ^ n i * (C' * gmax G (x (j₀ + i)) (2 ^ k i * s (j₀ + i))) := by gcongr
      _ = _ := by ring
  have h2 : ∀ z ∈ ball (0 : ℂ) (1 / 2 ^ (m + 1)), G (F z) = 0 := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := by
      refine ball_subset_ball ?_ hz
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have h3 := (hG.cont.tendsto _).comp (hlim.tendsto_at hz1)
    refine le_antisymm ?_ (hG.nonneg _)
    have h4 : Tendsto (fun j : ℕ => C₀ * (1 / ((φ j : ℝ) + 1))) atTop (𝓝 (C₀ * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul C₀
    rw [mul_zero] at h4
    refine le_of_tendsto_of_tendsto' h3 h4 fun j => ?_
    simp only [Function.comp]
    set i := φ j
    refine (green_rs_le hG _ _ (hT0 i).le (mem_ball_zero_iff.1 hz).le).trans ?_
    have hsi := hs (j₀ + i)
    have h5 : T i * (1 / 2 ^ (m + 1)) ≤ s (j₀ + i) / 2 := by
      have h6 : (2 : ℝ) ^ (k i + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (hkm i)
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      calc T i ≤ 2 ^ m * s (j₀ + i) := by simp only [hT]; gcongr
        _ = _ := by rw [pow_succ]; ring
    have h6 : s (j₀ + i) ≤ T i :=
      le_mul_of_one_le_left hsi.le (one_le_pow₀ (by norm_num))
    have h7 := hlt (j₀ + i)
    have h8 : gmax G (x (j₀ + i)) (s (j₀ + i) / 2) ≤ gmax G (x (j₀ + i)) (T i) / (i + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h9 : ((i : ℝ) + 1) * gmax G (x (j₀ + i)) (s (j₀ + i) / 2) ≤
          (((j₀ + i : ℕ) : ℝ) + 1) * gmax G (x (j₀ + i)) (s (j₀ + i) / 2) := by
        have := gmax_nonneg hG (x (j₀ + i)) (half_pos hsi).le
        gcongr; linarith [(Nat.cast_nonneg j₀ : (0 : ℝ) ≤ j₀)]
      have h10 := gmax_mono hG (x (j₀ + i)) hsi.le h6
      linarith
    calc _ ≤ (P.natDegree : ℝ) ^ n i * gmax G (x (j₀ + i)) (s (j₀ + i) / 2) := by
          gcongr
          exact gmax_mono hG _ (by have := hT0 i; positivity) h5
      _ ≤ (P.natDegree : ℝ) ^ n i * (gmax G (x (j₀ + i)) (T i) / (i + 1)) := by gcongr
      _ = ((P.natDegree : ℝ) ^ n i * gmax G (x (j₀ + i)) (T i)) * (1 / (i + 1)) := by ring
      _ ≤ _ := by gcongr; exact hn2 i
  have h3 := limit_const hG hF hF0 (by positivity) h2 a ha1
  rw [h3, julia_green hG hF0] at h1
  exact absurd h1 (not_le.2 (by positivity))

end

/-! ### Doubling excludes parabolic cycles -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- An iterate with multiplier one at a fixed point `z` of the Julia set contradicts doubling. -/
private lemma not_doubling_of_deriv_one (hP : 2 ≤ P.natDegree) (hG : IsGreen P G)
    (hD : Doubling P G)
    {z : ℂ} (hz : z ∈ juliaSet P) {N : ℕ} (hN : 0 < N) (hfix : (ev P)^[N] z = z)
    (hd : HasDerivAt (ev P)^[N] 1 z) : False := by
  obtain ⟨C, hC1, hC⟩ := hD
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
  have h1 : HasDerivAt ((ev P)^[N])^[l] 1 z := by simpa using hd.iterate z hfix l
  have h2 : ((ev P)^[N])^[l] z = z := Function.iterate_fixed hfix l
  have h3 : ∀ᶠ w in 𝓝 z, ‖((ev P)^[N])^[l] w - z‖ ≤ 2 * ‖w - z‖ := by
    have h4 := (hasDerivAt_iff_isLittleO.1 h1).def one_pos
    filter_upwards [h4] with w hw
    rw [h2, smul_eq_mul, mul_one, one_mul] at hw
    have := norm_add_le (((ev P)^[N])^[l] w - z - (w - z)) (w - z)
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  set s := min δ 1 with hs
  have hs0 : 0 < s := lt_min hδ one_pos
  obtain ⟨w, hw, hwG⟩ := exists_gmax hG z (half_pos hs0).le
  have h5 : dist w z < δ := lt_of_le_of_lt hw (by linarith [min_le_left δ 1])
  have h6 := h4 h5
  rw [← dist_eq_norm, ← dist_eq_norm] at h6
  have h7 : G (((ev P)^[N])^[l] w) ≤ gmax G z s := le_gmax hG (by linarith)
  rw [← Function.iterate_mul, hG.eqn, hwG] at h7
  have h8 := hC z hz s hs0 (min_le_right _ _)
  have h9 := gmax_pos hG hz (half_pos hs0)
  have h10 : (P.natDegree : ℝ) ^ (N * l) ≤ C := le_of_mul_le_mul_right (h7.trans h8) h9
  have h11 : (2 : ℝ) ^ l ≤ (P.natDegree : ℝ) ^ (N * l) := by
    calc (2 : ℝ) ^ l ≤ 2 ^ (N * l) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left l hN)
      _ ≤ _ := by gcongr; exact degree_two hP
  linarith

/-- A fixed point of multiplier one of an iterate lies in the Julia set. -/
private lemma mem_julia_of_deriv_one (hP : 2 ≤ P.natDegree) (hG : IsGreen P G)
    {z : ℂ} {N : ℕ} (hN : 0 < N) (hfix : (ev P)^[N] z = z)
    (hd : HasDerivAt (ev P)^[N] 1 z) : z ∈ juliaSet P := by
  by_contra hzJ
  have hzA : z ∉ basinOfInfinity P := (hG.zero_iff z).1 (green_of_fixed hP hG hN hfix)
  set r := infDist z (juliaSet P) with hr
  have hr0 : 0 < r := infDist_julia_pos hP hG hzJ
  have hsub : ∀ w ∈ ball z r, G w = 0 := by
    intro w hw
    rw [hG.zero_iff]
    intro hwA
    exact hzA (subset_basin_of_connected hG (convex_ball z r).isPreconnected
      (fun u hu => ball_disjoint_julia le_rfl hu) hw hwA (mem_ball_self hr0))
  obtain ⟨R, hR1, hR⟩ := green_bdd hG 0
  set g := (ev P)^[N] with hg
  have hgG : ∀ l, ∀ w ∈ ball z r, ‖g^[l] w‖ ≤ R := by
    intro l w hw
    refine hR _ ?_
    rw [hg, ← Function.iterate_mul, hG.eqn, hsub w hw, mul_zero]
  have hgd : ∀ l, Differentiable ℂ g^[l] := fun l => (evn_differentiable P N).iterate l
  set ψ : ℕ → ℂ → ℂ := fun l w => (∑ i ∈ Finset.range (l + 1), g^[i] w) / ((l : ℂ) + 1) with hψ
  have hl0 : ∀ l : ℕ, ((l : ℂ) + 1) ≠ 0 := fun l => by exact_mod_cast Nat.succ_ne_zero l
  have hψd : ∀ l, Differentiable ℂ (ψ l) := fun l =>
    (Differentiable.fun_sum fun i _ => hgd i).div_const _
  have hψb : ∀ l, ∀ w ∈ ball z r, ‖ψ l w‖ ≤ R := by
    intro l w hw
    have h1 : ‖(l : ℂ) + 1‖ = (l : ℝ) + 1 := by
      have : ((l : ℂ) + 1) = (((l : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp only [hψ]
    rw [norm_div, h1, div_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hgG i w hw).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; linarith
  obtain ⟨φ, hφ, Ψ, hΨ, hlim⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel
    (isOpen_ball (x := z) (ε := r)) ψ (fun l => (hψd l).differentiableOn)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball (C := R) (by linarith) hψb)
  have hzb : z ∈ ball z r := mem_ball_self hr0
  have hderiv : deriv Ψ z = 1 := by
    have h1 := (hlim.deriv (Eventually.of_forall fun l => (hψd _).differentiableOn)
      isOpen_ball).tendsto_at hzb
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun l => ?_)
    have h2 : HasDerivAt (ψ (φ l))
        ((∑ _i ∈ Finset.range (φ l + 1), (1 : ℂ)) / ((φ l : ℂ) + 1)) z := by
      refine (HasDerivAt.fun_sum fun i _ => ?_).div_const _
      simpa using hd.iterate z hfix i
    rw [Function.comp, h2.deriv, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; exact (div_self (hl0 _)).symm
  have hinv : ∀ᶠ w in 𝓝 z, Ψ (g w) = Ψ w := by
    have h1 : ∀ᶠ w in 𝓝 z, g w ∈ ball z r := by
      refine (evn_continuous P N).continuousAt.eventually ?_
      rw [show (ev P)^[N] z = z from hfix]; exact ball_mem_nhds z hr0
    filter_upwards [h1, ball_mem_nhds z hr0] with w hw1 hw
    have h2 := (hlim.tendsto_at hw1).sub (hlim.tendsto_at hw)
    have h3 : Tendsto (fun l => ψ (φ l) (g w) - ψ (φ l) w) atTop (𝓝 0) := by
      have h4 : Tendsto (fun l : ℕ => (2 * R) * (1 / ((φ l : ℝ) + 1))) atTop (𝓝 (2 * R * 0)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul _
      rw [mul_zero] at h4
      refine squeeze_zero_norm (fun l => ?_) h4
      have h5 : ψ (φ l) (g w) - ψ (φ l) w = (g^[φ l + 1] w - w) / ((φ l : ℂ) + 1) := by
        simp only [hψ]
        rw [← sub_div]
        congr 1
        rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => g^[i] w)]
        simp only [← Function.iterate_succ_apply, Function.iterate_zero, id]
        ring
      have h6 : ‖(φ l : ℂ) + 1‖ = (φ l : ℝ) + 1 := by
        have : ((φ l : ℂ) + 1) = (((φ l : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h5, norm_div, h6, mul_one_div]
      gcongr
      have h7 := hgG (φ l + 1) w hw
      have h8 := hgG 0 w hw
      rw [Function.iterate_zero, id] at h8
      exact (norm_sub_le _ _).trans (by linarith)
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h3)
  have hstrict : HasStrictDerivAt Ψ 1 z := by
    rw [← hderiv]
    exact (hΨ.analyticAt (ball_mem_nhds z hr0)).hasStrictDerivAt
  have hid : ∀ᶠ w in 𝓝 z, g w = w := by
    have h1 := (hstrict.hasStrictFDerivAt_equiv one_ne_zero).eventually_left_inverse
    have h2 : ∀ᶠ w in 𝓝 z, (hstrict.hasStrictFDerivAt_equiv one_ne_zero).localInverse _ _ _
        (Ψ (g w)) = g w := by
      have h3 : Tendsto g (𝓝 z) (𝓝 z) := by
        have := (evn_continuous P N).tendsto z
        rwa [show (ev P)^[N] z = z from hfix] at this
      exact h3.eventually h1
    filter_upwards [h1, h2, hinv] with w a b c
    rw [← b, c, a]
  have hall : g = id := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := z)
    ((evn_differentiable P N).differentiableOn.analyticOnNhd isOpen_univ) analyticOnNhd_id hid
  obtain ⟨w, hw⟩ := nonempty_basin hG
  have h1 := hG.eqn N w
  rw [← hg, hall, id] at h1
  have h2 := (hG.pos_iff w).2 hw
  have h3 : (2 : ℝ) ≤ (P.natDegree : ℝ) ^ N :=
    (degree_two hP).trans (le_self_pow₀ (by linarith [degree_two hP]) (by omega))
  nlinarith

private theorem no_parabolic_of_doubling (hP : 2 ≤ P.natDegree) (hG : IsGreen P G)
    (hD : Doubling P G) :
    ¬ HasParabolicCycle P := by
  rintro ⟨z, n, hn, hz, m, hm, hmul⟩
  have h1 : HasDerivAt (ev P)^[n] (deriv ((ev P)^[n]) z) z :=
    (evn_differentiable P n z).hasDerivAt
  have h2 : HasDerivAt (ev P)^[n * m] 1 z := by
    rw [Function.iterate_mul, ← hmul]
    exact h1.iterate z hz m
  have h3 : (ev P)^[n * m] z = z := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hz m
  exact not_doubling_of_deriv_one hP hG hD
    (mem_julia_of_deriv_one hP hG (Nat.mul_pos hn hm) h3 h2) (Nat.mul_pos hn hm) h3 h2

end

/-! ### Compactness of normalised rescalings -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- Limits of normalised rescalings are nonconstant when the maxima are doubling. -/
private lemma norm_limit (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hD : Doubling P G) {C₀ : ℝ}
    {n : ℕ → ℕ} {x : ℕ → ℂ} {s : ℕ → ℝ} (hx : ∀ j, x j ∈ juliaSet P) (hs : ∀ j, 0 < s j)
    (hs1 : ∀ j, s j ≤ 1) (h1 : ∀ j, 1 ≤ (P.natDegree : ℝ) ^ n j * gmax G (x j) (s j))
    (h2 : ∀ j, (P.natDegree : ℝ) ^ n j * gmax G (x j) (s j) ≤ C₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun j => rs P (n (φ j)) (x (φ j)) (s (φ j))) F atTop
        (ball 0 1) ∧ F 0 ∈ juliaSet P ∧ ∃ a ∈ ball (0 : ℂ) 1, 0 < G (F a) := by
  obtain ⟨C, hC1, hC⟩ := hD
  obtain ⟨φ, hφ, F, hF, hlim⟩ := rs_subseq hG n x s (C := C₀) (by
    intro j z hz
    refine (green_rs_le hG _ _ (hs j).le (mem_ball_zero_iff.1 hz).le).trans ?_
    rw [mul_one]; exact h2 j)
  refine ⟨φ, hφ, F, hF, hlim, limit_zero_mem hP hG (fun j => hx (φ j)) hlim, ?_⟩
  choose z hz hzG using fun j => exists_green_rs hG (n (φ j)) (x (φ j)) (hs (φ j))
    (r := 1 / 2) (by norm_num)
  obtain ⟨a, ha, ψ, hψ, hza⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).tendsto_subseq
    (fun j => mem_closedBall_zero_iff.2 (hz j))
  have ha1 : a ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ha
  refine ⟨a, ha1, ?_⟩
  have h3 := (hG.cont.tendsto _).comp (lim_comp (F := fun j => rs P (n (φ (ψ j)))
    (x (φ (ψ j))) (s (φ (ψ j)))) hF (lim_subseq hlim hψ) ha1 hza)
  have hC0 : 0 < C := by linarith
  refine lt_of_lt_of_le (by positivity : 0 < 1 / C) (ge_of_tendsto' h3 fun j => ?_)
  simp only [Function.comp, hzG]
  set i := φ (ψ j)
  rw [div_le_iff₀ hC0, mul_one_div]
  calc (1 : ℝ) ≤ _ := h1 i
    _ ≤ (P.natDegree : ℝ) ^ n i * (C * gmax G (x i) (s i / 2)) := by
      gcongr; exact hC _ (hx i) _ (hs i) (hs1 i)
    _ = _ := by ring

/-- Normalised rescalings stay away from their central value on some circle. -/
private lemma circle_lower (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hD : Doubling P G) (C₀ : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ juliaSet P, ∀ s, 0 < s → s ≤ 1 → ∀ n : ℕ,
      1 ≤ (P.natDegree : ℝ) ^ n * gmax G x s → (P.natDegree : ℝ) ^ n * gmax G x s ≤ C₀ →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w : ℂ, ‖w‖ = r → κ ≤ dist (rs P n x s w) (rs P n x s 0) := by
  by_contra hcon
  push Not at hcon
  choose x hx s hs hs1 n h1 h2 h3 using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨φ, hφ, F, hF, hlim, hF0, a, ha, haG⟩ := norm_limit hP hG hD hx hs hs1 h1 h2
  have hmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ r : ℝ, 0 < r → r < 1 → ∃ w : ℂ, ‖w‖ = r ∧ F w = F 0 := by
    intro r hr hr1
    choose w hw hwd using fun j => h3 (φ j) r hr hr1
    obtain ⟨b, hb, ψ, hψ, hwb⟩ := (isCompact_sphere (0 : ℂ) r).tendsto_subseq
      (fun j => mem_sphere_zero_iff_norm.2 (hw j))
    have hb1 : b ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hb]; exact hr1
    refine ⟨b, mem_sphere_zero_iff_norm.1 hb, ?_⟩
    have hlim' : TendstoLocallyUniformlyOn (fun j => rs P (n (φ (ψ j)))
        (x (φ (ψ j))) (s (φ (ψ j)))) F atTop (ball 0 1) := lim_subseq hlim hψ
    have h4 := (lim_comp hF hlim' hb1 hwb).dist (hlim'.tendsto_at hmem)
    have h5 : Tendsto (fun j : ℕ => 1 / ((φ (ψ j) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop
    exact dist_le_zero.1 (le_of_tendsto_of_tendsto' h4 h5 fun j => (hwd (ψ j)).le)
  have hF' := hF.analyticOnNhd isOpen_ball
  have hconst : ∀ᶠ w in 𝓝 0, F w = F 0 := by
    rcases (hF' 0 hmem).eventually_eq_or_eventually_ne (analyticAt_const (v := F 0)) with h | h
    · exact h
    · exfalso
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨δ, hδ, h⟩ := h
      obtain ⟨w, hw, hw'⟩ := key (min (δ / 2) (1 / 2)) (by positivity)
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      refine h (y := w) ?_ ?_ hw'
      · rw [dist_zero_right, hw]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · intro h0
        rw [mem_singleton_iff.1 h0, norm_zero] at hw
        have : 0 < min (δ / 2) (1 / 2) := by positivity
        linarith
  have h4 : EqOn F (fun _ => F 0) (ball 0 1) := hF'.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball _ _).isPreconnected hmem hconst
  rw [h4 ha, julia_green hG hF0] at haG
  exact lt_irrefl _ haG

/-- Rescaled iterates with very small Green function are almost constant. -/
private lemma small_green (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ x ∈ juliaSet P, ∀ s, 0 < s → ∀ n : ℕ,
      (P.natDegree : ℝ) ^ n * gmax G x s ≤ e → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      dist (rs P n x s z) (rs P n x s 0) ≤ η := by
  by_contra hcon
  push Not at hcon
  choose x hx s hs n h1 z hz h2 using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
  have hle1 : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ 1 := fun j =>
    div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by positivity)
  have hb : ∀ j, ∀ z ∈ ball (0 : ℂ) 1, G (rs P (n j) (x j) (s j) z) ≤ 1 / ((j : ℝ) + 1) := by
    intro j z hz
    refine (green_rs_le hG _ _ (hs j).le (mem_ball_zero_iff.1 hz).le).trans ?_
    rw [mul_one]; exact h1 j
  obtain ⟨φ, hφ, F, hF, hlim⟩ := rs_subseq hG n x s (C := 1)
    (fun j z hz => (hb j z hz).trans (hle1 j))
  have hF0 : F 0 ∈ juliaSet P := limit_zero_mem hP hG (fun j => hx (φ j)) hlim
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, G (F z) = 0 := by
    intro z hz
    refine le_antisymm (le_of_tendsto_of_tendsto' ((hG.cont.tendsto _).comp (hlim.tendsto_at hz))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun j => ?_) (hG.nonneg _)
    exact hb (φ j) z hz
  have h4 := limit_const hG hF hF0 one_pos h3
  obtain ⟨a, ha, ψ, hψ, hza⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).tendsto_subseq
    (fun j => mem_closedBall_zero_iff.2 (hz (φ j)))
  have ha1 : a ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ha
  have hlim' : TendstoLocallyUniformlyOn (fun j => rs P (n (φ (ψ j)))
      (x (φ (ψ j))) (s (φ (ψ j)))) F atTop (ball 0 1) := lim_subseq hlim hψ
  have h5 := (lim_comp hF hlim' ha1 hza).dist (hlim'.tendsto_at (mem_ball_self one_pos))
  rw [h4 a ha1, dist_self] at h5
  exact absurd (ge_of_tendsto' h5 fun j => (h2 (φ (ψ j))).le) (not_le.2 hη)

private lemma add_pow_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (N : ℕ) :
    (a + b) ^ N ≤ a ^ N + N * b := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : a ^ N ≤ 1 := pow_le_one₀ ha (by linarith)
    have h2 : (0 : ℝ) ≤ N * b := by positivity
    calc (a + b) ^ (N + 1) = (a + b) ^ N * (a + b) := pow_succ _ _
      _ ≤ (a ^ N + N * b) * (a + b) := by gcongr
      _ = a ^ (N + 1) + a ^ N * b + N * b * (a + b) := by ring
      _ ≤ a ^ (N + 1) + 1 * b + N * b * 1 := by gcongr
      _ = _ := by push_cast; ring

/-- Uniform Lipschitz bounds for finitely many iterates on a disc. -/
private lemma exists_lip (P : Polynomial ℂ) (R : ℝ) (K : ℕ) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ k ≤ K, ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R,
      dist ((ev P)^[k] u) ((ev P)^[k] v) ≤ Λ * dist u v := by
  induction K with
  | zero =>
    refine ⟨1, le_rfl, fun k hk u _ v _ => ?_⟩
    rw [Nat.le_zero.1 hk]; simp
  | succ K ih =>
    obtain ⟨Λ, hΛ, h⟩ := ih
    have hcd : Continuous (deriv (ev P)^[K + 1]) :=
      ((evn_differentiable P (K + 1)).contDiff (n := 1)).continuous_deriv le_rfl
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).image hcd).isBounded.exists_norm_le
    refine ⟨max Λ B, le_max_of_le_left hΛ, fun k hk u hu v hv => ?_⟩
    rcases Nat.le_succ_iff.1 hk with hk | rfl
    · exact (h k hk u hu v hv).trans (by gcongr; exact le_max_left _ _)
    · rw [dist_eq_norm, dist_eq_norm]
      refine ((convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => evn_differentiable P (K + 1) x)
        (fun x hx => hB _ (mem_image_of_mem _ hx)) hv hu).trans ?_
      gcongr; exact le_max_right _ _

end

/-! ### Doubling excludes recurrent critical points in the Julia set -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- At arbitrarily small scales some normalised rescaling at `c` is flat to order `N` at `0`, up to
an arbitrarily small error. -/
private def Flat (P : Polynomial ℂ) (G : ℂ → ℝ) (c : ℂ) (C₀ : ℝ) (N : ℕ) (B : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ s : ℝ, ∃ n : ℕ, 0 < s ∧ s < η ∧ s ≤ 1 ∧
    1 ≤ (P.natDegree : ℝ) ^ n * gmax G c s ∧ (P.natDegree : ℝ) ^ n * gmax G c s ≤ C₀ ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → dist (rs P n c s z) (rs P n c s 0) ≤ B * (2 * ‖z‖) ^ N + η

private lemma recurrence_times {c : ℂ}
    (h : c ∈ closure (Set.range fun n : ℕ => (ev P)^[n + 1] c)) {τ : ℝ} (hτ : 0 < τ) (m₀ : ℕ) :
    ∃ m, m₀ ≤ m ∧ dist ((ev P)^[m + 1] c) c < τ := by
  by_cases hp : ∃ p : ℕ, (ev P)^[p + 1] c = c
  · obtain ⟨p, hp⟩ := hp
    refine ⟨(p + 1) * (m₀ + 1) - 1, ?_, ?_⟩
    · have : m₀ + 1 ≤ (p + 1) * (m₀ + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos p)
      omega
    · have h1 : (p + 1) * (m₀ + 1) - 1 + 1 = (p + 1) * (m₀ + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos m₀))
      rw [h1, Function.iterate_mul, Function.iterate_fixed hp, dist_self]; exact hτ
  · push Not at hp
    by_contra hcon
    push Not at hcon
    have h1 : (Set.range fun n : ℕ => (ev P)^[n + 1] c) ⊆
        ((fun n : ℕ => (ev P)^[n + 1] c) '' Iio m₀) ∪ {w | τ ≤ dist w c} := by
      rintro _ ⟨n, rfl⟩
      rcases lt_or_ge n m₀ with hn | hn
      · exact Or.inl ⟨n, hn, rfl⟩
      · exact Or.inr (hcon n hn)
    have h2 : IsClosed (((fun n : ℕ => (ev P)^[n + 1] c) '' Iio m₀) ∪ {w | τ ≤ dist w c}) :=
      ((finite_Iio m₀).image _).isClosed.union (isClosed_le continuous_const (by fun_prop))
    rcases closure_minimal h1 h2 h with ⟨n, -, hn⟩ | h3
    · exact hp n hn
    · rw [mem_ofPred_eq, dist_self] at h3; linarith

private lemma flat_step (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hD : Doubling P G) {C₀ : ℝ}
    (hC₀ : (P.natDegree : ℝ) ≤ C₀) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ c ∈ juliaSet P, P.derivative.eval c = 0 →
      c ∈ closure (Set.range fun n : ℕ => (ev P)^[n + 1] c) → ∀ N : ℕ, 1 ≤ N → ∀ B : ℝ, 0 ≤ B →
      Flat P G c C₀ N B → Flat P G c C₀ (2 * N) (Λ * B) := by
  obtain ⟨κ, hκ, hcirc⟩ := circle_lower hP hG hD C₀
  obtain ⟨e, he, hsmall⟩ := small_green hP hG (η := κ / 3) (by positivity)
  obtain ⟨C, hC1, hC⟩ := hD
  have hC0 : 0 < C := by linarith
  have hd2 := degree_two hP
  obtain ⟨R, hR1, hR⟩ := green_bdd hG C₀
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (C₀ * C ^ 2 / e) (one_lt_two (α := ℝ))
  obtain ⟨Λ, hΛ1, hΛ⟩ := exists_lip P R K
  refine ⟨Λ, hΛ1, fun c hc hcrit hrec N hN B hB hflat η hη => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  set η₁ := min η (1 / 4) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  set η' := min (η₁ / (4 * Λ)) (κ / 6) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨s, n, hs, hsη, hs1, hn1, hn2, hF⟩ := hflat η' hη'0
  obtain ⟨r, hr0, hr1, hr⟩ := hcirc c hc s hs hs1 n hn1 hn2
  set τ := min (min (1 / 8) (r / 2)) (η' / (2 * (B * N + 1))) with hτ
  have hBN : 0 ≤ B * N := by positivity
  have hτ0 : 0 < τ := by positivity
  have hτ8 : τ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hτr : τ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hτη : B * (N * (2 * τ)) ≤ η' := by
    have h1 : τ ≤ η' / (2 * (B * N + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- an escaping point
  obtain ⟨z₁, hz₁, hz₁A⟩ := exists_basin_near hG hc hη₁0
  obtain ⟨m₀, hm₀⟩ := (hz₁A.eventually_ge_atTop (‖c‖ + s)).exists_forall_of_atTop
  obtain ⟨m', hm', hmc⟩ := recurrence_times hrec (mul_pos hτ0 hs) m₀
  set m := m' + 1 with hm
  set Bad : Set ℂ := closedBall c η₁ ∩ {w | s ≤ dist ((ev P)^[m] w) c} with hBad
  have hBadc : IsCompact Bad := (isCompact_closedBall c η₁).inter_right
    (isClosed_le continuous_const ((evn_continuous P m).dist continuous_const))
  have hz₁B : z₁ ∈ Bad := by
    refine ⟨ball_subset_closedBall hz₁, ?_⟩
    have h1 : ‖c‖ + s ≤ ‖(ev P)^[m] z₁‖ := hm₀ m (by omega)
    rw [mem_ofPred_eq, dist_eq_norm]
    linarith [norm_sub_norm_le ((ev P)^[m] z₁) c]
  obtain ⟨w₀, hw₀, hmin⟩ := hBadc.exists_isMinOn ⟨z₁, hz₁B⟩
    (f := fun w => dist w c) (by fun_prop)
  set t := dist w₀ c with ht
  have ht0 : 0 < t := by
    rcases (dist_nonneg (x := w₀) (y := c)).eq_or_lt with h | h
    · have h1 : w₀ = c := dist_eq_zero.1 h.symm
      have h2 := hw₀.2
      rw [h1, mem_ofPred_eq] at h2
      nlinarith
    · exact h
  have htη : t < η₁ := lt_of_le_of_lt (hmin hz₁B) hz₁
  have hin : ∀ w, dist w c ≤ t → dist ((ev P)^[m] w) c ≤ s := by
    have h1 : ball c t ⊆ {w | dist ((ev P)^[m] w) c ≤ s} := by
      intro w hw
      by_contra h
      have h' : s < dist ((ev P)^[m] w) c := not_le.1 h
      have h2 : w ∈ Bad := ⟨(mem_ball.1 hw).le.trans htη.le, h'.le⟩
      exact absurd (hmin h2) (not_le.2 hw)
    intro w hw
    have h2 : w ∈ closure (ball c t) := by rw [closure_ball c ht0.ne']; exact hw
    exact closure_minimal h1 (isClosed_le ((evn_continuous P m).dist continuous_const)
      continuous_const) h2
  have hw₀s : dist ((ev P)^[m] w₀) c = s := le_antisymm (hin w₀ le_rfl) hw₀.2
  -- the transition map
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  set H : ℂ → ℂ := fun z => ((ev P)^[m] (c + (t : ℂ) * z) - c) / s with hH
  have hHnorm : ∀ z, ‖H z‖ = dist ((ev P)^[m] (c + (t : ℂ) * z)) c / s := by
    intro z
    rw [hH, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm]
  have hH1 : ∀ z, ‖z‖ ≤ 1 → ‖H z‖ ≤ 1 := by
    intro z hz
    rw [hHnorm, div_le_one hs]
    refine hin _ ?_
    rw [dist_rs_arg c ht0.le]; nlinarith
  have hHd : Differentiable ℂ H :=
    (((evn_differentiable P m).comp (by fun_prop)).sub_const _).div_const _
  have hH0 : ‖H 0‖ < τ := by
    rw [hHnorm, mul_zero, add_zero, div_lt_iff₀ hs]; exact hmc
  have hFH : ∀ z, rs P n c s (H z) = rs P (n + m) c t z := by
    intro z
    simp only [rs, hH]
    rw [mul_div_cancel₀ _ hs', add_sub_cancel, ← Function.iterate_add_apply]
  have hHder : HasDerivAt H 0 0 := by
    have h1 : HasDerivAt (ev P) 0 c := by
      have := P.hasDerivAt c
      rwa [hcrit] at this
    have h2 : HasDerivAt (ev P)^[m] 0 c := by
      rw [hm, Function.iterate_succ]
      have := (evn_differentiable P m' (ev P c)).hasDerivAt.comp c h1
      rwa [mul_zero] at this
    have h3 : HasDerivAt (fun z : ℂ => c + (t : ℂ) * z) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (t : ℂ)).const_add c
    have gen : ∀ g : ℂ → ℂ, HasDerivAt g 0 c →
        HasDerivAt (fun z : ℂ => g (c + (t : ℂ) * z)) (0 * t) 0 := by
      intro g hg
      have h4 : HasDerivAt g 0 (c + (t : ℂ) * 0) := by rwa [mul_zero, add_zero]
      exact h4.comp (0 : ℂ) h3
    have h4 := gen _ h2
    have h5 := (h4.sub_const c).div_const (s : ℂ)
    simpa using h5
  have hschw : ∀ z, ‖z‖ < 1 → dist (H z) (H 0) ≤ 2 * ‖z‖ ^ 2 := by
    intro z hz
    have h1 := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := H) (c := 0) (z := z)
      (R₁ := 1) (R₂ := 2) (n := 1) hHd.differentiableOn (fun w hw => by
        rw [mem_closedBall, dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        linarith [hH1 w (mem_ball_zero_iff.1 hw).le, hH1 0 (by simp)])
      (by
        have := hasDerivAt_iff_isLittleO.1 hHder
        simp only [smul_zero, sub_zero] at this
        simp only [sub_zero, pow_one]
        exact this.norm_right) (mem_ball_zero_iff.2 hz)
    simpa using h1
  have hHq : ∀ z, ‖z‖ ≤ 1 / 4 → ‖H z‖ ≤ 1 / 4 ∧ 2 * ‖H z‖ ≤ (2 * ‖z‖) ^ 2 + 2 * τ := by
    intro z hz
    have h1 := hschw z (by linarith)
    rw [dist_eq_norm] at h1
    have h2 := norm_add_le (H z - H 0) (H 0)
    rw [sub_add_cancel] at h2
    have h3 : ‖z‖ ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
    constructor
    · linarith
    · nlinarith
  have hFHb : ∀ z, ‖z‖ ≤ 1 / 4 →
      dist (rs P n c s (H z)) (rs P n c s 0) ≤ B * (2 * ‖z‖) ^ (2 * N) + 2 * η' := by
    intro z hz
    obtain ⟨h1, h2⟩ := hHq z hz
    have h3 : (2 * ‖z‖) ^ 2 ≤ (1 / 2) ^ 2 := by gcongr; linarith
    calc _ ≤ B * (2 * ‖H z‖) ^ N + η' := hF _ h1
      _ ≤ B * ((2 * ‖z‖) ^ 2 + 2 * τ) ^ N + η' := by gcongr
      _ ≤ B * (((2 * ‖z‖) ^ 2) ^ N + N * (2 * τ)) + η' := by
        gcongr
        exact add_pow_le_aux (by positivity) (by positivity) (by linarith) N
      _ ≤ _ := by rw [← pow_mul]; linarith
  have hFH0 : dist (rs P n c s (H 0)) (rs P n c s 0) ≤ 2 * η' := by
    have := hFHb 0 (by simp)
    have h1 : 2 * N ≠ 0 := by omega
    simpa [h1] using this
  -- the size of the new rescaling
  set E := (P.natDegree : ℝ) ^ (n + m) * gmax G c t with hE
  have hEpos : 0 < E := mul_pos (pow_pos (by linarith) _) (gmax_pos hG hc ht0)
  have hGle : ∀ z, ‖z‖ ≤ 1 → G (rs P (n + m) c t z) ≤ C₀ := by
    intro z hz
    rw [← hFH]
    refine (green_rs_le hG n c hs.le (hH1 z hz)).trans ?_
    rwa [mul_one]
  have hEle : E ≤ C₀ := by
    obtain ⟨ζ, hζ, h⟩ := exists_green_rs hG (n + m) c ht0 (r := 1) zero_le_one
    rw [mul_one] at h
    rw [hE, ← h]; exact hGle ζ hζ
  have hElow : e / C ^ 2 ≤ E := by
    by_contra hcon
    push Not at hcon
    rw [lt_div_iff₀ (by positivity)] at hcon
    have h4t : 4 * t ≤ 1 := by linarith [min_le_right η (1 / 4)]
    have h1 := doubling_iter hC1 hC hc 2 (s := 4 * t) (by positivity) h4t
    have h2 : 4 * t / 2 ^ 2 = t := by ring
    rw [h2] at h1
    have h3 : (P.natDegree : ℝ) ^ (n + m) * gmax G c (4 * t) ≤ e := by
      calc _ ≤ (P.natDegree : ℝ) ^ (n + m) * (C ^ 2 * gmax G c t) := by gcongr
        _ = E * C ^ 2 := by rw [hE]; ring
        _ ≤ e := hcon.le
    have h4 := hsmall c hc (4 * t) (by positivity) (n + m) h3
    have h5 : ∀ ζ, ‖ζ‖ ≤ 1 → dist (rs P n c s (H ζ)) (rs P n c s (H 0)) ≤ κ / 3 := by
      intro ζ hζ
      have h6 := h4 (ζ / 4) (by rw [norm_div]; norm_num; linarith)
      have h7 : rs P (n + m) c (4 * t) (ζ / 4) = rs P (n + m) c t ζ := by
        simp only [rs]; congr 2; push_cast; ring
      rw [h7, rs_zero, ← rs_zero (n + m) c t] at h6
      rwa [hFH, hFH]
    have h6 : 2 * η' ≤ κ / 3 := by linarith [min_le_right (η₁ / (4 * Λ)) (κ / 6)]
    have hζ₀ : ‖H ((w₀ - c) / t)‖ = 1 := by
      rw [hHnorm, mul_div_cancel₀ _ ht', add_sub_cancel, hw₀s, div_self hs.ne']
    have hζ₀' : (w₀ - c) / t ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        ← dist_eq_norm, ← ht, div_self ht0.ne']
    obtain ⟨ζ, hζ, hζr⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected.intermediate_value
      (mem_closedBall_self zero_le_one) hζ₀' (f := fun z => ‖H z‖)
      hHd.continuous.norm.continuousOn (show r ∈ Icc _ _ from
        ⟨by linarith, by rw [hζ₀]; exact hr1.le⟩)
    have h7 := hr (H ζ) hζr
    have h8 := h5 ζ (mem_closedBall_zero_iff.1 hζ)
    have h9 := dist_triangle (rs P n c s (H ζ)) (rs P n c s (H 0)) (rs P n c s 0)
    linarith
  obtain ⟨k, hk1, hk2⟩ := exists_norm_aux hP hEpos hEle
  rw [max_eq_left hC₀] at hk2
  have hkK : k ≤ K := by
    have h1 : (2 : ℝ) ^ k * (e / C ^ 2) ≤ C₀ := by
      refine le_trans ?_ hk2
      gcongr
    have h2 : (2 : ℝ) ^ k ≤ C₀ * C ^ 2 / e := by
      rw [le_div_iff₀ he]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h1
      exact h1
    exact ((pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (h2.trans_lt hK)).le
  refine ⟨t, k + (n + m), ht0, htη.trans_le (min_le_left _ _), by
    linarith [min_le_right η (1 / 4)], by rw [pow_add, mul_assoc]; exact hk1,
    by rw [pow_add, mul_assoc]; exact hk2, fun z hz => ?_⟩
  have h1 : ∀ z, rs P (k + (n + m)) c t z = (ev P)^[k] (rs P (n + m) c t z) := fun z => by
    simp only [rs]; rw [Function.iterate_add_apply]
  have h2 : ∀ z, ‖z‖ ≤ 1 → rs P (n + m) c t z ∈ closedBall (0 : ℂ) R := fun z hz =>
    mem_closedBall_zero_iff.2 (hR _ (hGle z hz))
  rw [h1, h1]
  refine (hΛ k hkK _ (h2 z (by linarith)) _ (h2 0 (by simp))).trans ?_
  rw [← hFH, ← hFH]
  have h3 := dist_triangle_right (rs P n c s (H z)) (rs P n c s (H 0)) (rs P n c s 0)
  have h4 := hFHb z hz
  have h5 : Λ * (4 * η') ≤ η := by
    have h6 : η' ≤ η₁ / (4 * Λ) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h6
    linarith [min_le_left η (1 / 4)]
  calc _ ≤ Λ * (B * (2 * ‖z‖) ^ (2 * N) + 4 * η') := by gcongr; linarith
    _ = Λ * B * (2 * ‖z‖) ^ (2 * N) + Λ * (4 * η') := by ring
    _ ≤ _ := by gcongr

private lemma superexp_small {Λ A a θ : ℝ} (hΛ : 1 ≤ Λ) (hA : 0 ≤ A) (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 0 < θ) : ∃ T : ℕ, A * Λ ^ T * a ^ (2 ^ T) < θ := by
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * Λ) by positivity)
    ha1
  have h1 : Tendsto (fun T : ℕ => (T : ℝ) ^ 1 / 2 ^ T) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  have h2 : Tendsto (fun T : ℕ => A * (1 / 2 : ℝ) ^ T) atTop (𝓝 (A * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul A
  rw [mul_zero] at h2
  obtain ⟨T, hT1, hT2⟩ := ((h1.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity))).and (h2.eventually (gt_mem_nhds hθ))).exists
  refine ⟨T, lt_of_le_of_lt ?_ hT2⟩
  have h3 : T * q ≤ 2 ^ T := by
    rw [pow_one, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hT1
    have h4 : (T : ℝ) * q ≤ 2 ^ T := by nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
    exact_mod_cast h4
  rw [mul_assoc]
  gcongr
  calc Λ ^ T * a ^ (2 ^ T) ≤ Λ ^ T * a ^ (T * q) := by
        gcongr ?_ * ?_
        exact pow_le_pow_of_le_one ha0.le ha1.le h3
    _ = (Λ * a ^ q) ^ T := by rw [mul_pow, ← pow_mul, mul_comm q T]
    _ ≤ (1 / 2) ^ T := by
      gcongr
      rw [lt_div_iff₀ (by positivity)] at hq
      linarith

private theorem nonrecurrent_of_doubling (hP : 2 ≤ P.natDegree) (hG : IsGreen P G)
    (hD : Doubling P G) :
    CriticalPointsInJuliaNonrecurrent P := by
  intro c hc hcrit hrec
  obtain ⟨C₁, hC₁, hnorm⟩ := exists_normalised hP hG 1
  set C₀ := max C₁ P.natDegree with hC₀
  obtain ⟨R, hR1, hR⟩ := green_bdd hG C₀
  obtain ⟨Λ, hΛ1, hstep⟩ := flat_step hP hG hD (le_max_right C₁ (P.natDegree : ℝ))
  have hall : ∀ T : ℕ, Flat P G c C₀ (2 ^ T) (Λ ^ T * (2 * R)) := by
    intro T
    induction T with
    | zero =>
      intro η hη
      obtain ⟨n, hn1, hn2⟩ := hnorm c hc (min (η / 2) 1) (by positivity) (min_le_right _ _)
      set s := min (η / 2) 1 with hs
      have hs0 : 0 < s := by positivity
      have hn2' : (P.natDegree : ℝ) ^ n * gmax G c s ≤ C₀ := hn2.trans (le_max_left _ _)
      refine ⟨s, n, hs0, by linarith [min_le_left (η / 2) 1], min_le_right _ _, hn1, hn2',
        fun z hz => ?_⟩
      have hb : ∀ z, ‖z‖ ≤ 1 → ‖rs P n c s z‖ ≤ R := fun z hz => hR _
        ((green_rs_le hG n c hs0.le hz).trans (by rwa [mul_one]))
      have h2 : dist (rs P n c s z) (rs P n c s 0) ≤ 2 * R / 1 * dist z 0 := by
        refine Complex.dist_le_div_mul_dist_of_mapsTo_ball
          (rs_differentiable _ _ _).differentiableOn
          (fun w hw => ?_) (mem_ball_zero_iff.2 (by linarith))
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans
          (by linarith [hb w (mem_ball_zero_iff.1 hw).le, hb 0 (by simp)])
      rw [div_one, dist_zero_right] at h2
      rw [pow_zero, pow_zero, pow_one, one_mul]
      have : 0 ≤ R * ‖z‖ := by positivity
      linarith
    | succ T ih =>
      have := hstep c hc hcrit hrec (2 ^ T) Nat.one_le_two_pow _ (by positivity) ih
      rwa [← mul_assoc, ← pow_succ', ← pow_succ'] at this
  obtain ⟨C, hC1, hC⟩ := hD
  have hC0 : 0 < C := by linarith
  have huc := (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous
    hG.cont.continuousOn
  obtain ⟨θ, hθ, hθ'⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / C ^ 3) (by positivity)
  obtain ⟨T, hT⟩ := superexp_small hΛ1 (show 0 ≤ 2 * R by linarith)
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) (half_pos hθ)
  obtain ⟨s, n, hs, hsη, hs1, hn1, hn2, hF⟩ := hall T (θ / 2) (half_pos hθ)
  obtain ⟨ζ, hζ, h⟩ := exists_green_rs hG n c hs (r := 1 / 8) (by norm_num)
  have h1 := hF ζ (by linarith)
  have h2 : dist (rs P n c s ζ) (rs P n c s 0) < θ := by
    refine h1.trans_lt ?_
    have h3 : (2 * ‖ζ‖) ^ 2 ^ T ≤ (1 / 4) ^ 2 ^ T := by gcongr; linarith
    have h4 : Λ ^ T * (2 * R) * (2 * ‖ζ‖) ^ 2 ^ T ≤ 2 * R * Λ ^ T * (1 / 4) ^ 2 ^ T := by
      rw [mul_comm (Λ ^ T)]; gcongr
    linarith
  have hb : ∀ z, ‖z‖ ≤ 1 → rs P n c s z ∈ closedBall (0 : ℂ) R := fun z hz =>
    mem_closedBall_zero_iff.2 (hR _ ((green_rs_le hG n c hs.le hz).trans (by rwa [mul_one])))
  have h3 := hθ' _ (hb ζ (by linarith)) _ (hb 0 (by simp)) h2
  have h4 : G (rs P n c s 0) = 0 := by
    rw [rs_zero]; exact julia_green hG ((julia_evn_iff hP hG n c).2 hc)
  rw [h4, h, Real.dist_eq, sub_zero] at h3
  have h5 := (le_abs_self _).trans_lt h3
  have h6 := doubling_iter hC1 hC hc 3 hs hs1
  have h7 : s / 2 ^ 3 = s * (1 / 8) := by ring
  rw [h7] at h6
  rw [lt_div_iff₀ (by positivity)] at h5
  have h8 : (P.natDegree : ℝ) ^ n * gmax G c s ≤
      (P.natDegree : ℝ) ^ n * (C ^ 3 * gmax G c (s * (1 / 8))) := by gcongr
  linarith

end

/-! ### Growth of the Green function under doubling -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

private lemma mem_julia_of_limit (hG : IsGreen P G) {u : ℕ → ℂ} {w : ℂ} (hu : Tendsto u atTop (𝓝 w))
    (huA : ∀ᶠ j in atTop, u j ∈ basinOfInfinity P) (hw : G w = 0) : w ∈ juliaSet P := by
  rw [juliaSet, (isOpen_basin hG).frontier_eq]
  exact ⟨mem_closure_of_tendsto hu huA, (hG.zero_iff w).1 hw⟩

/-- Blow-up data at points of the basin close to the Julia set. -/
private lemma blowup (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hD : Doubling P G) {x z : ℕ → ℂ}
    (hx : ∀ j, x j ∈ juliaSet P) (hz : ∀ j, z j ∈ basinOfInfinity P)
    (hxz : ∀ j, infDist (z j) (juliaSet P) = dist (z j) (x j))
    (hδ : ∀ j, dist (z j) (x j) ≤ 1 / 4) :
    ∃ C₀ : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ n : ℕ → ℕ, ∃ F : ℂ → ℂ, ∃ ζ : ℂ,
      ‖ζ‖ = 1 / 4 ∧ DifferentiableOn ℂ F (ball 0 1) ∧ F 0 ∈ juliaSet P ∧
      (∃ a ∈ ball (0 : ℂ) 1, 0 < G (F a)) ∧
      (∀ j, 1 ≤ (P.natDegree : ℝ) ^ n j * gmax G (x (φ j)) (4 * dist (z (φ j)) (x (φ j)))) ∧
      (∀ j, (P.natDegree : ℝ) ^ n j * gmax G (x (φ j)) (4 * dist (z (φ j)) (x (φ j))) ≤ C₀) ∧
      Tendsto (fun j => (P.natDegree : ℝ) ^ n j * G (z (φ j))) atTop (𝓝 (G (F ζ))) ∧
      ∀ w ∈ ball ζ (1 / 16), ∃ v : ℕ → ℂ, (∀ᶠ j in atTop,
        dist (v j) (z (φ j)) ≤ infDist (z (φ j)) (juliaSet P) / 2) ∧
        Tendsto (fun j => (ev P)^[n j] (v j)) atTop (𝓝 (F w)) := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_normalised hP hG 1
  have hδ0 : ∀ j, 0 < dist (z j) (x j) := fun j => by
    rw [← hxz]; exact infDist_julia_pos hP hG fun h => julia_notMem hG h (hz j)
  set s : ℕ → ℝ := fun j => 4 * dist (z j) (x j) with hs
  have hs0 : ∀ j, 0 < s j := fun j => by have := hδ0 j; positivity
  have hs1 : ∀ j, s j ≤ 1 := fun j => by have := hδ j; simp only [hs]; linarith
  choose n hn1 hn2 using fun j => hC₀ _ (hx j) (s j) (hs0 j) (hs1 j)
  obtain ⟨φ, hφ, F, hF, hlim, hF0, ha⟩ := norm_limit hP hG hD hx hs0 hs1 hn1 hn2
  set ζ : ℕ → ℂ := fun j => (z (φ j) - x (φ j)) / (s (φ j) : ℂ) with hζ
  have hζn : ∀ j, ‖ζ j‖ = 1 / 4 := by
    intro j
    simp only [hζ]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs0 _), ← dist_eq_norm]
    simp only [hs]
    have := hδ0 (φ j)
    field_simp
  have hsc : ∀ j, ((s j : ℝ) : ℂ) ≠ 0 := fun j => by exact_mod_cast (hs0 j).ne'
  have hζz : ∀ j, x (φ j) + (s (φ j) : ℂ) * ζ j = z (φ j) := by
    intro j; simp only [hζ]; rw [mul_div_cancel₀ _ (hsc _), add_sub_cancel]
  obtain ⟨b, hb, ψ, hψ, hzb⟩ := (isCompact_sphere (0 : ℂ) (1 / 4)).tendsto_subseq
    (fun j => mem_sphere_zero_iff_norm.2 (hζn j))
  have hbn := mem_sphere_zero_iff_norm.1 hb
  have hb1 : b ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hbn]; norm_num
  have hlim' := lim_subseq hlim hψ
  refine ⟨C₀, φ ∘ ψ, hφ.comp hψ, fun j => n (φ (ψ j)), F, b, hbn, hF, hF0, ha,
    fun j => hn1 _, fun j => hn2 _, ?_, ?_⟩
  · refine ((hG.cont.tendsto _).comp (lim_comp hF hlim' hb1 hzb)).congr fun j => ?_
    simp only [Function.comp]
    rw [green_rs hG, hζz]
  · intro w hw
    have hw1 : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have := norm_sub_norm_le w b
      rw [mem_ball, dist_eq_norm] at hw
      linarith
    refine ⟨fun j => x (φ (ψ j)) + (s (φ (ψ j)) : ℂ) * w, ?_, hlim'.tendsto_at hw1⟩
    filter_upwards [hzb.eventually (ball_mem_nhds b (show (0 : ℝ) < 1 / 16 by norm_num))]
      with j hj
    simp only [Function.comp] at hj ⊢
    have h1 : dist w (ζ (ψ j)) ≤ 1 / 8 := by
      have := dist_triangle_right w (ζ (ψ j)) b
      linarith [mem_ball.1 hw, mem_ball.1 hj]
    rw [← hζz, dist_add_left, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hs0 _), ← dist_eq_norm, hζz, hxz]
    have h2 := hs0 (φ (ψ j))
    calc s (φ (ψ j)) * dist w (ζ (ψ j)) ≤ s (φ (ψ j)) * (1 / 8) := by gcongr
      _ = _ := by simp only [hs]; ring

/-- Points of the basin see the full size of the Green function at their scale. -/
private lemma green_lower (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hD : Doubling P G) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ juliaSet P, ∀ z ∈ basinOfInfinity P,
      infDist z (juliaSet P) = dist z x → dist z x ≤ 1 / 4 → c * gmax G x (4 * dist z x) ≤ G z := by
  by_contra hcon
  push Not at hcon
  choose x hx z hz hxz hδ hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨C₀, φ, hφ, n, F, ζ, hζ, hF, hF0, ⟨a, ha, haG⟩, hn1, hn2, hGz, hw⟩ :=
    blowup hP hG hD hx hz hxz hδ
  have hsmall : Tendsto (fun j => (P.natDegree : ℝ) ^ n j * G (z (φ j))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun j : ℕ => C₀ * (1 / ((φ j : ℝ) + 1))) atTop (𝓝 (C₀ * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul C₀
    rw [mul_zero] at h4
    refine squeeze_zero (fun j => mul_nonneg (by positivity) (hG.nonneg _)) (fun j => ?_) h4
    calc _ ≤ (P.natDegree : ℝ) ^ n j *
          (1 / ((φ j : ℝ) + 1) * gmax G (x (φ j)) (4 * dist (z (φ j)) (x (φ j)))) := by
            gcongr; exact (hlt (φ j)).le
      _ = ((P.natDegree : ℝ) ^ n j * gmax G (x (φ j)) (4 * dist (z (φ j)) (x (φ j)))) *
          (1 / ((φ j : ℝ) + 1)) := by ring
      _ ≤ _ := by gcongr; exact hn2 j
  have hJ : ∀ w ∈ ball ζ (1 / 16), F w ∈ juliaSet P := by
    intro w hwb
    obtain ⟨v, hv, hvF⟩ := hw w hwb
    refine mem_julia_of_limit hG hvF ?_ ?_
    · filter_upwards [hv] with j hj
      rw [basin_evn_iff hP hG]
      refine ball_subset_basin hG (hz (φ j)) le_rfl ?_
      have h0 : 0 < infDist (z (φ j)) (juliaSet P) :=
        infDist_julia_pos hP hG fun h => julia_notMem hG h (hz _)
      rw [mem_ball]; linarith
    · have h1 := (hG.cont.tendsto _).comp hvF
      refine tendsto_nhds_unique h1 ?_
      have h5 := hsmall.const_mul 5
      rw [mul_zero] at h5
      refine squeeze_zero' (Eventually.of_forall fun j => hG.nonneg _) ?_ h5
      filter_upwards [hv] with j hj
      have h2 := (harnack hG (ball_subset_basin hG (hz (φ j)) le_rfl) hj).1
      simp only [Function.comp]
      rw [hG.eqn]
      calc _ ≤ (P.natDegree : ℝ) ^ n j * (5 * G (z (φ j))) := by gcongr
        _ = _ := by ring
  have hζ1 : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ]; norm_num
  have hF' := hF.analyticOnNhd isOpen_ball
  rcases (hF' ζ hζ1).eventually_constant_or_nhds_le_map_nhds with h | h
  · have h4 : EqOn F (fun _ => F ζ) (ball 0 1) := hF'.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball _ _).isPreconnected hζ1 h
    rw [h4 ha, julia_green hG (hJ ζ (mem_ball_self (by norm_num)))] at haG
    exact lt_irrefl _ haG
  · have h1 : F '' ball ζ (1 / 16) ∈ 𝓝 (F ζ) := h (image_mem_map (ball_mem_nhds _ (by norm_num)))
    have h2 : juliaSet P ∈ 𝓝 (F ζ) := mem_of_superset h1 (by rintro _ ⟨w, hw, rfl⟩; exact hJ w hw)
    have h3 := mem_interior_iff_mem_nhds.2 h2
    rw [interior_julia hG] at h3
    exact h3

/-- One step along which the Green function grows by a definite factor. -/
private lemma growth_step (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hD : Doubling P G) (R : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ basinOfInfinity P, ‖z‖ ≤ R →
      ∃ z', dist z' z ≤ infDist z (juliaSet P) / 2 ∧ (1 + η) * G z ≤ G z' := by
  obtain ⟨c, hc, hlow⟩ := green_lower hP hG hD
  by_contra hcon
  push Not at hcon
  choose z hz hzR hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
    (fun j => mem_closedBall_zero_iff.2 (hzR j))
  have h1 : Tendsto (fun j : ℕ => 1 + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add 1
  rw [add_zero] at h1
  have hinf : Tendsto (fun j => infDist (z (φ j)) (juliaSet P)) atTop
      (𝓝 (infDist y (juliaSet P))) := ((continuous_infDist_pt _).tendsto y).comp hlim
  by_cases hyA : y ∈ basinOfInfinity P
  · -- interior case
    have hδ0 : 0 < infDist y (juliaSet P) :=
      infDist_julia_pos hP hG fun h => julia_notMem hG h hyA
    refine no_localMax hP hG hyA ?_
    filter_upwards [ball_mem_nhds y (show 0 < infDist y (juliaSet P) / 8 by positivity)] with w hw
    have h2 := h1.mul ((hG.cont.tendsto y).comp hlim)
    rw [one_mul] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [hlim.eventually (ball_mem_nhds y (show 0 < infDist y (juliaSet P) / 8 by
      positivity)), hinf.eventually (lt_mem_nhds (show infDist y (juliaSet P) / 2 <
      infDist y (juliaSet P) by linarith))] with j hj1 hj2
    refine (hlt (φ j) w ?_).le
    have := dist_triangle_right w (z (φ j)) y
    simp only [Function.comp] at hj1
    linarith [mem_ball.1 hw, mem_ball.1 hj1]
  · -- blow-up case
    have hyG : G y = 0 := (hG.zero_iff y).2 hyA
    have hyJ : y ∈ juliaSet P := mem_julia_of_limit hG hlim (Eventually.of_forall fun j => hz _) hyG
    rw [infDist_zero_of_mem hyJ] at hinf
    obtain ⟨j₀, hj₀⟩ := (hinf.eventually (gt_mem_nhds
      (show (0 : ℝ) < 1 / 4 by norm_num))).exists_forall_of_atTop
    choose x hx hxz using fun j => (isCompact_julia hG).exists_infDist_eq_dist
      (nonempty_julia hP hG) (z (φ (j₀ + j)))
    obtain ⟨C₀, ψ, hψ, n, F, ζ, hζ, hF, hF0, ⟨a, ha, haG⟩, hn1, hn2, hGz, hw⟩ :=
      blowup hP hG hD hx (fun j => hz (φ (j₀ + j))) hxz
        (fun j => by rw [← hxz]; exact (hj₀ _ (Nat.le_add_right _ _)).le)
    have hFζ : c ≤ G (F ζ) := by
      refine ge_of_tendsto' hGz fun j => ?_
      have h2 := hlow _ (hx (ψ j)) _ (hz _) (hxz (ψ j)) (by
        rw [← hxz]; exact (hj₀ _ (Nat.le_add_right _ _)).le)
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * ((P.natDegree : ℝ) ^ n j * gmax G (x (ψ j))
            (4 * dist (z (φ (j₀ + ψ j))) (x (ψ j)))) := by gcongr; exact hn1 j
        _ = (P.natDegree : ℝ) ^ n j * (c * gmax G (x (ψ j))
            (4 * dist (z (φ (j₀ + ψ j))) (x (ψ j)))) := by ring
        _ ≤ _ := by gcongr
    have hFA : F ζ ∈ basinOfInfinity P := (hG.pos_iff _).1 (hc.trans_le hFζ)
    have hmax : ∀ w ∈ ball ζ (1 / 16), G (F w) ≤ G (F ζ) := by
      intro w hwb
      obtain ⟨v, hv, hvF⟩ := hw w hwb
      have h3 : Tendsto (fun j : ℕ => 1 + 1 / ((φ (j₀ + ψ j) : ℝ) + 1)) atTop (𝓝 (1 + 0)) := by
        have h4 : Tendsto (fun j => φ (j₀ + ψ j)) atTop atTop :=
          hφ.tendsto_atTop.comp (tendsto_atTop_mono (fun j => Nat.le_add_left _ _)
            hψ.tendsto_atTop)
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp h4).const_add 1
      have h4 := h3.mul hGz
      rw [add_zero, one_mul] at h4
      refine le_of_tendsto_of_tendsto ((hG.cont.tendsto _).comp hvF) h4 ?_
      filter_upwards [hv] with j hj
      simp only [Function.comp]
      rw [hG.eqn]
      have h5 := (hlt _ _ hj).le
      calc _ ≤ (P.natDegree : ℝ) ^ n j * ((1 + 1 / ((φ (j₀ + ψ j) : ℝ) + 1)) *
            G (z (φ (j₀ + ψ j)))) := by gcongr
        _ = _ := by ring
    have hζ1 : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ]; norm_num
    have hF' := hF.analyticOnNhd isOpen_ball
    rcases (hF' ζ hζ1).eventually_constant_or_nhds_le_map_nhds with h | h
    · have h4 : EqOn F (fun _ => F ζ) (ball 0 1) := hF'.eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_ball _ _).isPreconnected hζ1 h
      have h5 : F 0 = F ζ := h4 (mem_ball_self one_pos)
      rw [← h5] at hFA
      exact julia_notMem hG hF0 hFA
    · refine no_localMax hP hG hFA (h ?_)
      rw [mem_map]
      filter_upwards [ball_mem_nhds ζ (show (0 : ℝ) < 1 / 16 by norm_num)] with w hw
      exact hmax w hw

/-- Polynomial growth of the Green function in terms of the distance to the Julia set. -/
private lemma poly_growth (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hD : Doubling P G) (R R' : ℝ) :
    ∃ A C : ℝ, 0 < A ∧ 1 ≤ C ∧ ∀ z ∈ basinOfInfinity P, ‖z‖ ≤ R → ∀ z', ‖z'‖ ≤ R' → ∀ k : ℕ,
      dist z' z ≤ 2 ^ k * infDist z (juliaSet P) → G z' ≤ A * C ^ k * G z := by
  obtain ⟨c, hc, hlow⟩ := green_lower hP hG hD
  obtain ⟨C, hC1, hC⟩ := hD
  have hC0 : 0 < C := by linarith
  obtain ⟨g₀, hg₀, hg₀'⟩ := gmax_lower hG (s := 1 / 2) (by norm_num)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R').image hG.cont).bddAbove
  set B' := max B 1 with hB'
  have hB'0 : 0 < B' := by positivity
  have hBle : ∀ z', ‖z'‖ ≤ R' → G z' ≤ B' := fun z' hz' =>
    (hB (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz'))).trans (le_max_left _ _)
  -- points far from the Julia set
  obtain ⟨g₁, hg₁, hg₁'⟩ : ∃ g₁ : ℝ, 0 < g₁ ∧ ∀ z ∈ basinOfInfinity P, ‖z‖ ≤ R →
      1 / 4 ≤ infDist z (juliaSet P) → g₁ ≤ G z := by
    set Z : Set ℂ := closedBall (0 : ℂ) R ∩ ({z | 1 / 4 ≤ infDist z (juliaSet P)} ∩
      closure (basinOfInfinity P)) with hZ
    have hZc : IsCompact Z := (isCompact_closedBall _ _).inter_right
      ((isClosed_le continuous_const (continuous_infDist_pt _)).inter isClosed_closure)
    rcases Z.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz h1 h2 => ?_⟩
      have : z ∈ Z := ⟨mem_closedBall_zero_iff.2 h1, h2, subset_closure hz⟩
      rw [h] at this; exact absurd this (notMem_empty z)
    · obtain ⟨z₀, hz₀, hmin⟩ := hZc.exists_isMinOn h hG.cont.continuousOn
      refine ⟨G z₀, ?_, fun z hz h1 h2 => hmin ⟨mem_closedBall_zero_iff.2 h1, h2,
        subset_closure hz⟩⟩
      rw [hG.pos_iff]
      by_contra h3
      have h4 : z₀ ∈ juliaSet P := by
        rw [juliaSet, (isOpen_basin hG).frontier_eq]; exact ⟨hz₀.2.2, h3⟩
      have h5 : 1 / 4 ≤ infDist z₀ (juliaSet P) := hz₀.2.1
      rw [infDist_zero_of_mem h4] at h5
      norm_num at h5
  refine ⟨B' / g₁ + C / c + B' / (c * g₀), C, by positivity, hC1,
    fun z hz hzR z' hz' k hd => ?_⟩
  have hGz := (hG.pos_iff z).2 hz
  have hCk : 1 ≤ C ^ k := one_le_pow₀ hC1
  have hmono : ∀ a : ℝ, 0 ≤ a → a ≤ B' / g₁ + C / c + B' / (c * g₀) → G z' ≤ a * C ^ k * G z →
      G z' ≤ (B' / g₁ + C / c + B' / (c * g₀)) * C ^ k * G z := fun a _ ha h => h.trans (by gcongr)
  have t1 : 0 < B' / g₁ := by positivity
  have t2 : 0 < C / c := by positivity
  have t3 : 0 < B' / (c * g₀) := by positivity
  obtain ⟨x, hx, hxz⟩ := (isCompact_julia hG).exists_infDist_eq_dist (nonempty_julia hP hG) z
  rcases le_or_gt (1 / 4) (infDist z (juliaSet P)) with hfar | hnear
  · refine hmono (B' / g₁) t1.le (by linarith) ?_
    have h1 := hg₁' z hz hzR hfar
    calc G z' ≤ B' := hBle z' hz'
      _ = B' / g₁ * 1 * g₁ := by field_simp
      _ ≤ _ := by gcongr
  · set δ := dist z x with hδ
    rw [hxz] at hd hnear
    have hδ0 : 0 < δ := by
      rw [← hxz]; exact infDist_julia_pos hP hG fun h => julia_notMem hG h hz
    have h1 := hlow x hx z hz hxz hnear.le
    have h2 : gmax G x δ ≤ G z / c := by
      rw [le_div_iff₀ hc, mul_comm]
      refine le_trans ?_ h1
      gcongr
      exact gmax_mono hG x hδ0.le (by linarith)
    have h3 : dist z' x ≤ 2 ^ (k + 1) * δ := by
      have := dist_triangle z' z x
      have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ]; nlinarith
    rcases le_or_gt (2 ^ (k + 1) * δ) 1 with hs | hs
    · refine hmono (C / c) t2.le (by linarith) ?_
      have h5 := doubling_iter hC1 hC hx (k + 1) (s := 2 ^ (k + 1) * δ) (by positivity) hs
      rw [mul_div_cancel_left₀ _ (by positivity)] at h5
      calc G z' ≤ _ := le_gmax hG h3
        _ ≤ C ^ (k + 1) * gmax G x δ := h5
        _ ≤ C ^ (k + 1) * (G z / c) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    · refine hmono (B' / (c * g₀)) t3.le (by linarith) ?_
      obtain ⟨l, hl1, hl2⟩ := exists_nat_pow_near (x := 1 / δ) (y := 2)
        ((one_le_div hδ0).2 (by linarith)) one_lt_two
      rw [le_div_iff₀ hδ0] at hl1
      rw [div_lt_iff₀ hδ0] at hl2
      have hlk : l ≤ k := by
        have h6 : (2 : ℝ) ^ l < 2 ^ (k + 1) := lt_of_mul_lt_mul_right (hl1.trans_lt hs) hδ0.le
        have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 h6
        omega
      have h5 := doubling_iter hC1 hC hx l (s := 2 ^ l * δ) (by positivity) hl1
      rw [mul_div_cancel_left₀ _ (by positivity)] at h5
      have h6 : g₀ ≤ gmax G x (2 ^ l * δ) := (hg₀' x hx).trans
        (gmax_mono hG x (by norm_num) (by rw [pow_succ] at hl2; linarith))
      have h7 : g₀ ≤ C ^ k * (G z / c) := by
        refine h6.trans (h5.trans ?_)
        have := gmax_nonneg hG x hδ0.le
        exact mul_le_mul (pow_le_pow_right₀ hC1 hlk) h2 this (by positivity)
      calc G z' ≤ B' := hBle z' hz'
        _ = B' / g₀ * g₀ := by field_simp
        _ ≤ B' / g₀ * (C ^ k * (G z / c)) := by gcongr
        _ = _ := by field_simp

end

/-! ### Injective rays inside proper polygonal rays -/

section

private lemma isCompact_seg (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- One step of the loop erasure of a proper polygonal ray. -/
private lemma erase_step {p : ℕ → ℂ}
    (hp : ∀ M : ℝ, ∃ N : ℕ, ∀ i ≥ N, ∀ q ∈ segment ℝ (p i) (p (i + 1)), M ≤ ‖q‖)
    (q : ℂ) (j : ℕ) (hq : q ∈ segment ℝ (p j) (p (j + 1)))
    (hj : ∀ i > j, q ∉ segment ℝ (p i) (p (i + 1))) :
    ∃ q' : ℂ, ∃ j' : ℕ, j < j' ∧ q' ∈ segment ℝ (p j') (p (j' + 1)) ∧
      (∀ i > j', q' ∉ segment ℝ (p i) (p (i + 1))) ∧ q' ≠ q ∧
      segment ℝ q q' ⊆ segment ℝ (p j) (p (j + 1)) ∧
      (∀ u ∈ segment ℝ q q', u ∈ segment ℝ (p j') (p (j' + 1)) → u = q') ∧
      ∀ i > j', ∀ u ∈ segment ℝ q q', u ∉ segment ℝ (p i) (p (i + 1)) := by
  classical
  set S : ℕ → Set ℂ := fun i => segment ℝ (p i) (p (i + 1)) with hS
  set T := segment ℝ q (p (j + 1)) with hT
  obtain ⟨M, hM⟩ := (isCompact_seg q (p (j + 1))).isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := hp (M + 1)
  have hbd : ∀ i, (S i ∩ T).Nonempty → i ≤ N := by
    rintro i ⟨u, hu, hu'⟩
    by_contra h
    have h1 := hN i (by omega) u hu
    have h2 := hM u hu'
    linarith
  have hne : ∃ i, i ≤ N ∧ (S i ∩ T).Nonempty := by
    have h1 : (S (j + 1) ∩ T).Nonempty := ⟨p (j + 1), left_mem_segment ℝ _ _,
      right_mem_segment ℝ _ _⟩
    exact ⟨j + 1, hbd _ h1, h1⟩
  set j' := Nat.findGreatest (fun i => (S i ∩ T).Nonempty) N with hj'
  have hj'S : (S j' ∩ T).Nonempty := by
    obtain ⟨i, hi, h⟩ := hne
    exact Nat.findGreatest_spec (P := fun i => (S i ∩ T).Nonempty) hi h
  have hjj' : j < j' := by
    have h1 : (S (j + 1) ∩ T).Nonempty := ⟨p (j + 1), left_mem_segment ℝ _ _,
      right_mem_segment ℝ _ _⟩
    exact Nat.le_findGreatest (P := fun i => (S i ∩ T).Nonempty) (hbd _ h1) h1
  have hmax : ∀ i > j', ∀ u ∈ T, u ∉ S i := by
    intro i hi u hu hu'
    have h1 : (S i ∩ T).Nonempty := ⟨u, hu', hu⟩
    exact absurd (Nat.le_findGreatest (P := fun i => (S i ∩ T).Nonempty) (hbd _ h1) h1)
      (not_le.2 hi)
  obtain ⟨q', hq', hmin⟩ := ((isCompact_seg (p j') (p (j' + 1))).inter
    (isCompact_seg q (p (j + 1)))).exists_isMinOn hj'S (f := fun u => dist q u) (by fun_prop)
  have hsub : segment ℝ q q' ⊆ T :=
    (convex_segment (𝕜 := ℝ) q (p (j + 1))).segment_subset (left_mem_segment ℝ _ _) hq'.2
  refine ⟨q', j', hjj', hq'.1, fun i hi => hmax i hi q' hq'.2, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact hj j' hjj' hq'.1
  · exact hsub.trans ((convex_segment (𝕜 := ℝ) (p j) (p (j + 1))).segment_subset hq
      (right_mem_segment ℝ _ _))
  · intro u hu huS
    have h1 : dist q q' ≤ dist q u := hmin ⟨huS, hsub hu⟩
    have h2 := dist_add_dist_of_mem_segment hu
    have h3 : dist u q' ≤ 0 := by linarith
    exact dist_le_zero.1 h3
  · exact fun i hi u hu => hmax i hi u (hsub hu)

/-- A proper polygonal ray contains the image of an injective proper ray with the same origin. -/
private theorem exists_arc {p : ℕ → ℂ}
    (hp : ∀ M : ℝ, ∃ N : ℕ, ∀ i ≥ N, ∀ q ∈ segment ℝ (p i) (p (i + 1)), M ≤ ‖q‖) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Ici 0) ∧ InjOn γ (Ici 0) ∧ γ 0 = p 0 ∧
      (∀ t, 0 ≤ t → ∃ i, γ t ∈ segment ℝ (p i) (p (i + 1))) ∧
      Tendsto (fun t => ‖γ t‖) atTop atTop := by
  classical
  set S : ℕ → Set ℂ := fun i => segment ℝ (p i) (p (i + 1)) with hS
  -- the states of the erasure
  let State := {x : ℂ × ℕ // x.1 ∈ S x.2 ∧ ∀ i > x.2, x.1 ∉ S i}
  have hinit : ∃ j, p 0 ∈ S j ∧ ∀ i > j, p 0 ∉ S i := by
    obtain ⟨N, hN⟩ := hp (‖p 0‖ + 1)
    have hbd : ∀ i, p 0 ∈ S i → i ≤ N := by
      intro i hi
      by_contra h
      have := hN i (by omega) _ hi
      linarith
    have h0 : p 0 ∈ S 0 := left_mem_segment ℝ _ _
    refine ⟨Nat.findGreatest (fun i => p 0 ∈ S i) N, Nat.findGreatest_spec
      (P := fun i => p 0 ∈ S i) (hbd 0 h0) h0, fun i hi hi' => ?_⟩
    exact absurd (Nat.le_findGreatest (P := fun i => p 0 ∈ S i) (hbd i hi') hi') (not_le.2 hi)
  obtain ⟨j₀, hj₀, hj₀'⟩ := hinit
  have hstep : ∀ x : State, ∃ y : State, x.1.2 < y.1.2 ∧ y.1.1 ≠ x.1.1 ∧
      segment ℝ x.1.1 y.1.1 ⊆ S x.1.2 ∧
      (∀ u ∈ segment ℝ x.1.1 y.1.1, u ∈ S y.1.2 → u = y.1.1) ∧
      ∀ i > y.1.2, ∀ u ∈ segment ℝ x.1.1 y.1.1, u ∉ S i := by
    rintro ⟨⟨q, j⟩, hq, hj⟩
    obtain ⟨q', j', h1, h2, h3, h4, h5, h6, h7⟩ := erase_step hp q j hq hj
    exact ⟨⟨⟨q', j'⟩, h2, h3⟩, h1, h4, h5, h6, h7⟩
  choose next hnext using hstep
  let x : ℕ → State := fun k => next^[k] ⟨⟨p 0, j₀⟩, hj₀, hj₀'⟩
  have hx : ∀ k, x (k + 1) = next (x k) := fun k => Function.iterate_succ_apply' _ _ _
  set q : ℕ → ℂ := fun k => (x k).1.1 with hq
  set j : ℕ → ℕ := fun k => (x k).1.2 with hj
  have hjlt : ∀ k, j k < j (k + 1) := fun k => by
    simp only [hj, hx]; exact (hnext (x k)).1
  have hjm : StrictMono j := strictMono_nat_of_lt_succ hjlt
  have hqne : ∀ k, q k ≠ q (k + 1) := fun k => by
    simp only [hq, hx]; exact (hnext (x k)).2.1.symm
  have hsub : ∀ k, segment ℝ (q k) (q (k + 1)) ⊆ S (j k) := fun k => by
    simp only [hq, hx]; exact (hnext (x k)).2.2.1
  have hadj : ∀ k, ∀ u ∈ segment ℝ (q k) (q (k + 1)), u ∈ S (j (k + 1)) → u = q (k + 1) :=
    fun k => by simp only [hq, hj, hx]; exact (hnext (x k)).2.2.2.1
  have hfar : ∀ k, ∀ i > j (k + 1), ∀ u ∈ segment ℝ (q k) (q (k + 1)), u ∉ S i :=
    fun k => by simp only [hq, hj, hx]; exact (hnext (x k)).2.2.2.2
  set γ : ℝ → ℂ := fun t => AffineMap.lineMap (q ⌊t⌋₊) (q (⌊t⌋₊ + 1)) (t - ⌊t⌋₊) with hγ
  have hγmem : ∀ t, 0 ≤ t → γ t ∈ segment ℝ (q ⌊t⌋₊) (q (⌊t⌋₊ + 1)) := by
    intro t ht
    rw [segment_eq_image_lineMap]
    exact ⟨t - ⌊t⌋₊, ⟨sub_nonneg.2 (Nat.floor_le ht), by
      linarith [Nat.lt_floor_add_one t]⟩, rfl⟩
  have hpiece : ∀ k : ℕ, ContinuousOn γ (Icc (k : ℝ) (k + 1)) := by
    intro k
    have h1 : ContinuousOn (fun t : ℝ => (AffineMap.lineMap (q k) (q (k + 1)) (t - k) : ℂ))
        (Icc (k : ℝ) (k + 1)) :=
      (AffineMap.lineMap_continuous.comp (continuous_id.sub continuous_const)).continuousOn
    refine h1.congr fun t ht => ?_
    rcases ht.2.lt_or_eq with h | h
    · have h2 : ⌊t⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1)).2 ⟨ht.1, h⟩
      simp only [hγ, h2]
    · have h2 : ⌊t⌋₊ = k + 1 := by
        rw [h]; exact_mod_cast Nat.floor_natCast (R := ℝ) (k + 1)
      simp only [hγ, h2]
      rw [h]; push_cast; simp
  have hIcc : ∀ n : ℕ, ContinuousOn γ (Icc 0 (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) = Icc 0 (n : ℝ) ∪ Icc (n : ℝ) (n + 1) := by
        push_cast
        rw [Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (by linarith)]
      rw [h1]
      exact ih.union_of_isClosed (hpiece n) isClosed_Icc isClosed_Icc
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine (hIcc n t ⟨ht, hn.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with u h1 h2
    exact ⟨h1, le_of_lt h2⟩
  · -- injectivity
    have key : ∀ s t, 0 ≤ s → 0 ≤ t → ⌊s⌋₊ < ⌊t⌋₊ → γ s ≠ γ t := by
      intro s t hs ht hlt heq
      have h1 := hγmem s hs
      have h2 := hγmem t ht
      rw [← heq] at h2
      have h3 := hsub _ h2
      rcases (Nat.succ_le_of_lt hlt).eq_or_lt with h | h
      · have h4 : γ s = q (⌊s⌋₊ + 1) := hadj _ _ h1 (by
          rw [show ⌊s⌋₊ + 1 = ⌊t⌋₊ from h]; exact h3)
        have h5 : (AffineMap.lineMap (q ⌊s⌋₊) (q (⌊s⌋₊ + 1)) (s - ⌊s⌋₊) : ℂ) =
            AffineMap.lineMap (q ⌊s⌋₊) (q (⌊s⌋₊ + 1)) (1 : ℝ) := by
          rw [AffineMap.lineMap_apply_one]; exact h4
        have h6 := AffineMap.lineMap_injective ℝ (hqne ⌊s⌋₊) h5
        linarith [Nat.lt_floor_add_one s]
      · exact hfar _ _ (hjm h) _ h1 h3
    intro s hs t ht heq
    rcases lt_trichotomy ⌊s⌋₊ ⌊t⌋₊ with h | h | h
    · exact absurd heq (key s t hs ht h)
    · simp only [hγ, h] at heq
      have := AffineMap.lineMap_injective ℝ (hqne ⌊t⌋₊) heq
      linarith
    · exact absurd heq.symm (key t s ht hs h)
  · simp [hγ, hq, x]
  · exact fun t ht => ⟨_, hsub _ (hγmem t ht)⟩
  · refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N, hN⟩ := hp M
    filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
    have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
    exact hN _ ((Nat.le_floor ht).trans (hjm.id_le _)) _ (hsub _ (hγmem t ht0))

end

/-! ### Doubling gives John arcs -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- A chain whose steps are comparable to a scale `δ` that must double within `M` steps stays
within a bounded multiple of the current scale from its origin. -/
private lemma chain_bound {z : ℕ → ℂ} {δ : ℕ → ℝ} {M m : ℕ}
    (hδ : ∀ k ≤ m, 0 < δ k) (hstep : ∀ k < m, dist (z (k + 1)) (z k) ≤ δ k / 2)
    (hhalf : ∀ k < m, δ k / 2 ≤ δ (k + 1))
    (hgrow : ∀ i, i + M ≤ m → (∀ j, i ≤ j → j ≤ i + M → δ j < 2 * δ i) →
      dist (z (i + M)) (z i) ≤ M * δ i → False) :
    ∀ k ≤ m, dist (z k) (z 0) ≤ 2 * M * 2 ^ M * δ k := by
  have hinner : ∀ i n, i + n ≤ m → (∀ j, i ≤ j → j < i + n → δ j < 2 * δ i) →
      dist (z (i + n)) (z i) ≤ n * δ i := by
    intro i n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro h1 h2
      have h3 := ih (by omega) (fun j hj hj' => h2 j hj (by omega))
      have h4 := hstep (i + n) (by omega)
      have h5 := h2 (i + n) (by omega) (by omega)
      have h6 := dist_triangle (z (i + n + 1)) (z (i + n)) (z i)
      rw [← add_assoc]; push_cast; linarith
  have hhalves : ∀ i n, i + n ≤ m → δ i ≤ 2 ^ n * δ (i + n) := by
    intro i n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h1
      have h2 := ih (by omega)
      have h3 := hhalf (i + n) (by omega)
      rw [← add_assoc, pow_succ]
      have h4 : (0 : ℝ) < 2 ^ n := by positivity
      nlinarith
  have hM : 1 ≤ M ∨ M = 0 := by omega
  have key : ∀ k ≤ m, ∃ i ≤ k, k < i + M ∧ dist (z i) (z 0) ≤ M * δ i ∧
      ∀ j, i ≤ j → j ≤ k → δ j < 2 * δ i := by
    rcases hM with hM | rfl
    swap
    · exfalso
      refine hgrow 0 (Nat.zero_le _) (fun j h1 h2 => ?_) (by simp)
      have : j = 0 := by omega
      rw [this]; linarith [hδ 0 (Nat.zero_le _)]
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (0 : ℝ) ≤ M * δ 0 := mul_nonneg (Nat.cast_nonneg M) (hδ 0 (Nat.zero_le _)).le
      refine ⟨0, le_rfl, by omega, by rwa [dist_self], fun j h1 h2 => ?_⟩
      have : j = 0 := by omega
      rw [this]; linarith [hδ 0 (Nat.zero_le _)]
    | succ k ih =>
      intro hk
      obtain ⟨i, hik, hkM, hi, hj⟩ := ih (by omega)
      rcases lt_or_ge (δ (k + 1)) (2 * δ i) with h | h
      · have hj' : ∀ j, i ≤ j → j ≤ k + 1 → δ j < 2 * δ i := by
          intro j h1 h2
          rcases Nat.le_succ_iff.1 h2 with h3 | rfl
          · exact hj j h1 h3
          · exact h
        refine ⟨i, by omega, ?_, hi, hj'⟩
        by_contra h1
        have h2 : k + 1 = i + M := by omega
        exact hgrow i (by omega) (fun j h3 h4 => hj' j h3 (by omega))
          (hinner i M (by omega) fun j h3 h4 => hj' j h3 (by omega))
      · refine ⟨k + 1, le_rfl, by omega, ?_, fun j h1 h2 => ?_⟩
        · have h1 := hinner i (k + 1 - i) (by omega) fun j h3 h4 => hj j h3 (by omega)
          rw [show i + (k + 1 - i) = k + 1 by omega] at h1
          have h2 : ((k + 1 - i : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : k + 1 - i ≤ M)
          have h3 := dist_triangle (z (k + 1)) (z i) (z 0)
          have h4 := hδ i (by omega)
          have h5 : ((k + 1 - i : ℕ) : ℝ) * δ i ≤ M * δ i := by gcongr
          have h6 : (M : ℝ) * (2 * δ i) ≤ M * δ (k + 1) := by gcongr
          linarith
        · have : j = k + 1 := by omega
          rw [this]; linarith [hδ (k + 1) hk]
  intro k hk
  obtain ⟨i, hik, hkM, hi, hj⟩ := key k hk
  have h1 := hinner i (k - i) (by omega) fun j h3 h4 => hj j h3 (by omega)
  have h2 := hhalves i (k - i) (by omega)
  rw [show i + (k - i) = k by omega] at h1 h2
  have h3 : ((k - i : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : k - i ≤ M)
  have h4 := dist_triangle (z k) (z i) (z 0)
  have h5 := hδ i (by omega)
  have h5' := hδ k hk
  have h6 : (2 : ℝ) ^ (k - i) ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
  have h7 : δ i ≤ 2 ^ M * δ k := h2.trans (by gcongr)
  calc dist (z k) (z 0) ≤ M * δ i + M * δ i := by
        have : ((k - i : ℕ) : ℝ) * δ i ≤ M * δ i := by gcongr
        linarith
    _ = 2 * M * δ i := by ring
    _ ≤ 2 * M * (2 ^ M * δ k) := by gcongr
    _ = _ := by ring

private theorem john_of_doubling (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hD : Doubling P G) :
    IsJohnDomainAtInfinity (basinOfInfinity P) := by
  classical
  obtain ⟨R₁, hR₁1, hR₁⟩ := basin_of_large hG
  have hJR : ∀ w ∈ juliaSet P, ‖w‖ ≤ R₁ := fun w hw =>
    not_lt.1 fun h => julia_notMem hG hw (hR₁ w h)
  obtain ⟨w₀, hw₀⟩ := nonempty_julia hP hG
  have hdJ : ∀ q, infDist q (juliaSet P) ≤ ‖q‖ + R₁ := fun q => by
    refine (infDist_le_dist_of_mem hw₀).trans ?_
    rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [hJR w₀ hw₀])
  have hdJ' : ∀ q, ‖q‖ - R₁ ≤ infDist q (juliaSet P) := fun q => by
    obtain ⟨w, hw, h⟩ := (isCompact_julia hG).exists_infDist_eq_dist ⟨w₀, hw₀⟩ q
    rw [h, dist_eq_norm]; linarith [norm_sub_norm_le q w, hJR w hw]
  set R := 4 * R₁ with hR
  obtain ⟨η, hη, hgs⟩ := growth_step hP hG hD R
  obtain ⟨A, C, hA, hC1, hpg⟩ := poly_growth hP hG hD R (8 * R₁)
  obtain ⟨κ, hκ⟩ := superexp_small (Λ := C) (A := A) (a := 1 / (1 + η)) (θ := 1) hC1 hA.le
    (by positivity) ((div_lt_one (by positivity)).2 (by linarith)) one_pos
  set M : ℕ := 2 ^ κ with hM
  have hκ' : A * C ^ κ < (1 + η) ^ M := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)] at hκ
    exact hκ
  have hMpos : 0 < M := Nat.two_pow_pos κ
  clear_value M
  choose! σ hσ1 hσ2 using hgs
  set c₀ : ℝ := 1 + 4 * M * 2 ^ M with hc₀
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hc₀9 : 9 ≤ c₀ := by
    have h1 : (2 : ℝ) ^ 1 ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hM1)
    rw [hc₀]; nlinarith
  refine ⟨1 / c₀, by positivity, fun z₁ hz₁ => ?_⟩
  set z : ℕ → ℂ := fun k => σ^[k] z₁ with hz
  have hz0 : z 0 = z₁ := rfl
  have hzs : ∀ k, z (k + 1) = σ (z k) := fun k => Function.iterate_succ_apply' _ _ _
  have hzA : ∀ k, (∀ i < k, ‖z i‖ ≤ R) → z k ∈ basinOfInfinity P := by
    intro k
    induction k with
    | zero => intro _; exact hz₁
    | succ k ih =>
      intro h
      have h1 := ih fun i hi => h i (by omega)
      have h2 := hσ1 (z k) h1 (h k (by omega))
      rw [hzs]
      refine ball_subset_basin hG h1 le_rfl ?_
      have h0 : 0 < infDist (z k) (juliaSet P) :=
        infDist_julia_pos hP hG fun h => julia_notMem hG h h1
      rw [mem_ball]; linarith
  have hzG : ∀ i k, (∀ l < i + k, ‖z l‖ ≤ R) → (1 + η) ^ k * G (z i) ≤ G (z (i + k)) := by
    intro i k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      have h1 := ih fun l hl => h l (by omega)
      have h2 := hσ2 (z (i + k)) (hzA _ fun l hl => h l (by omega)) (h (i + k) (by omega))
      rw [← add_assoc, hzs]
      refine le_trans ?_ h2
      rw [pow_succ]
      calc _ = (1 + η) * ((1 + η) ^ k * G (z i)) := by ring
        _ ≤ _ := by gcongr
  have hexit : ∃ k, R < ‖z k‖ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).image hG.cont).bddAbove
    have h0 := (hG.pos_iff _).2 hz₁
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / G z₁) (show 1 < 1 + η by linarith)
    rw [div_lt_iff₀ h0] at hk
    have h1 := hzG 0 k fun l _ => hcon l
    have h2 := hB (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hcon (0 + k))))
    rw [hz0] at h1
    linarith
  set m := Nat.find hexit with hm
  have hmR : R < ‖z m‖ := Nat.find_spec hexit
  have hltR : ∀ i < m, ‖z i‖ ≤ R := fun i hi => not_lt.1 (Nat.find_min hexit hi)
  have hzA' : ∀ k ≤ m, z k ∈ basinOfInfinity P := fun k hk =>
    hzA k fun i hi => hltR i (by omega)
  set δ : ℕ → ℝ := fun k => infDist (z k) (juliaSet P) with hδ
  have hδ0 : ∀ k ≤ m, 0 < δ k := fun k hk =>
    infDist_julia_pos hP hG fun h => julia_notMem hG h (hzA' k hk)
  have hst : ∀ k < m, dist (z (k + 1)) (z k) ≤ δ k / 2 := fun k hk => by
    rw [hzs]; exact hσ1 _ (hzA' k hk.le) (hltR k hk)
  have hz8 : ∀ k ≤ m, k ≠ 0 → ‖z k‖ ≤ 8 * R₁ := by
    intro k hk hk0
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have h1 := hst l (by omega)
    have h2 := hdJ (z l)
    have h3 := hltR l (by omega)
    have h4 := norm_sub_norm_le (z (l + 1)) (z l)
    rw [dist_eq_norm] at h1
    simp only [hδ] at h1
    change ‖z (l + 1)‖ ≤ _
    linarith
  have hchain := chain_bound (z := z) (δ := δ) (M := M) (m := m) hδ0 hst
    (fun k hk => by
      have h1 := hst k hk
      have h2 := infDist_le_infDist_add_dist (s := juliaSet P) (x := z k) (y := z (k + 1))
      rw [dist_comm] at h2
      simp only [hδ] at h1 ⊢
      linarith)
    (fun i hi _ hdist => by
      have h1 := hzG i M fun l hl => hltR l (by omega)
      have h2 := hpg (z i) (hzA' i (by omega)) (hltR i (by omega)) (z (i + M))
        (hz8 _ hi (by omega)) κ (by simpa [hM] using hdist)
      have h3 := (hG.pos_iff _).2 (hzA' i (by omega))
      have h4 := h1.trans h2
      exact absurd (le_of_mul_le_mul_right h4 h3) (not_le.2 hκ'))
  rw [hz0] at hchain
  -- the polygonal ray
  set p : ℕ → ℂ := fun i => if i ≤ m then z i else ((1 + ((i - m : ℕ) : ℝ) : ℝ) : ℂ) * z m with hp
  have hp1 : ∀ i ≤ m, p i = z i := fun i hi => by simp [hp, hi]
  have hp2 : ∀ n : ℕ, p (m + n) = ((1 + (n : ℝ) : ℝ) : ℂ) * z m := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [add_zero, hp1 m le_rfl]; simp
    · have h1 : ¬ (m + n ≤ m) := by omega
      simp [hp, h1]
  have hzm1 : 1 ≤ ‖z m‖ := by linarith
  have hray : ∀ n : ℕ, ∀ q ∈ segment ℝ (p (m + n)) (p (m + n + 1)),
      (1 + n) * ‖z m‖ ≤ ‖q‖ := by
    rintro n q ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : a • p (m + n) + b • p (m + n + 1) = ((1 + n + b : ℝ) : ℂ) * z m := by
      rw [add_assoc m n 1, hp2, hp2]
      have : (a : ℂ) = 1 - b := by
        have h2 := congrArg (fun x : ℝ => (x : ℂ)) hab
        push_cast at h2
        linear_combination h2
      simp only [Complex.real_smul]
      rw [this]; push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hseg : ∀ i, ∀ q ∈ segment ℝ (p i) (p (i + 1)), q ∈ basinOfInfinity P ∧
      1 / c₀ * ‖q - z₁‖ ≤ infDist q (juliaSet P) := by
    intro i q hq
    rcases lt_or_ge i m with hi | hi
    · rw [hp1 i hi.le, hp1 (i + 1) hi] at hq
      have h1 : dist q (z i) ≤ δ i / 2 := by
        have h2 := dist_add_dist_of_mem_segment hq
        have h3 := hst i hi
        rw [dist_comm] at h3
        rw [dist_comm q]
        linarith [dist_nonneg (x := q) (y := z (i + 1))]
      have h0 := hδ0 i hi.le
      refine ⟨ball_subset_basin hG (hzA' i hi.le) le_rfl ?_, ?_⟩
      · rw [mem_ball]; simp only [hδ] at h1 h0; linarith
      · have h2 := infDist_le_infDist_add_dist (s := juliaSet P) (x := z i) (y := q)
        rw [dist_comm] at h2
        have h3 := hchain i hi.le
        have h4 := dist_triangle q (z i) z₁
        rw [one_div, inv_mul_le_iff₀ (by positivity), ← dist_eq_norm]
        have h5 : δ i / 2 ≤ infDist q (juliaSet P) := by simp only [hδ] at h1 ⊢; linarith
        calc dist q z₁ ≤ c₀ * (δ i / 2) := by rw [hc₀]; linarith
          _ ≤ _ := by gcongr
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
      have h1 := hray n q hq
      have h2 : ‖z m‖ ≤ ‖q‖ := by
        refine le_trans ?_ h1
        exact le_mul_of_one_le_left (by linarith) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      have h3 : ‖z₁‖ ≤ ‖q‖ := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, hz0] at h2; exact h2
        · have := hltR 0 h
          rw [hz0] at this; linarith
      refine ⟨hR₁ q (by linarith), ?_⟩
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      have h4 := hdJ' q
      have h5 := norm_sub_le q z₁
      have h6 : 9 * infDist q (juliaSet P) ≤ c₀ * infDist q (juliaSet P) := by
        gcongr; exact infDist_nonneg
      linarith
  obtain ⟨γ, hγ1, hγ2, hγ3, hγ4, hγ5⟩ := exists_arc (p := p) (by
    intro B
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge B
    refine ⟨m + n₀, fun i hi q hq => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h1 := hray (n₀ + n) q (by simpa [add_assoc] using hq)
    refine le_trans ?_ h1
    push_cast
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
    nlinarith)
  refine ⟨γ, hγ1, hγ2, ?_, fun t ht => ?_, hγ5, fun t ht => ?_⟩
  · rw [hγ3, hp1 0 (Nat.zero_le _)]; exact hz0
  · obtain ⟨i, hi⟩ := hγ4 t ht; exact (hseg i _ hi).1
  · obtain ⟨i, hi⟩ := hγ4 t ht; exact (hseg i _ hi).2

end

/-! ### Pullbacks of discs and lifting -/

section

private lemma mem_cc_of_closure {F : Set ℂ} {x w : ℂ} (hx : x ∈ F)
    (hw : w ∈ closure (connectedComponentIn F x)) (hwF : w ∈ F) :
    w ∈ connectedComponentIn F x := by
  have h1 : IsPreconnected (insert w (connectedComponentIn F x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hw subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset hwF (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- A component of the preimage of a connected open set under an open and closed map maps onto
that set. -/
private lemma image_cc {f : ℂ → ℂ} (hfc : Continuous f) (hfo : IsOpenMap f) (hfcl : IsClosedMap f)
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {x : ℂ} (hx : f x ∈ U) :
    f '' connectedComponentIn (f ⁻¹' U) x = U := by
  set V := connectedComponentIn (f ⁻¹' U) x with hV
  have hVo : IsOpen V := (hU.preimage hfc).connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hsub : f '' V ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩; exact connectedComponentIn_subset (f ⁻¹' U) x hv
  refine subset_antisymm hsub ?_
  refine hUc.subset_of_closure_inter_subset (hfo _ hVo) ⟨f x, hx, mem_image_of_mem f hxV⟩ ?_
  rintro u ⟨hu, huU⟩
  obtain ⟨v, hv, rfl⟩ := hfcl.closure_image_subset V hu
  exact mem_image_of_mem f (mem_cc_of_closure hx hv huU)

/-- Lifting maps from convex plane domains through a proper map, away from critical values. -/
private lemma lift_general {f : ℂ → ℂ} (hfc : Continuous f) (hfo : IsOpenMap f)
    (hfcl : IsClosedMap f)
    {U V : Set ℂ} (hV : IsOpen V) (hVU : MapsTo f V U)
    (hcl : ∀ w ∈ closure V, f w ∈ U → w ∈ V) (hfin : ∀ u, (f ⁻¹' {u}).Finite)
    {s : Set ℂ} (hloc : ∀ w ∈ V, f w ∈ s → ∃ f', f' ≠ 0 ∧ HasStrictDerivAt f f' w)
    {A : Set ℂ} (hA : Convex ℝ A) (hAo : IsOpen A) {h : ℂ → ℂ} (hh : ContinuousOn h A)
    (hhU : MapsTo h A U) (hhs : MapsTo h A s) {a₀ e₀ : ℂ} (ha₀ : a₀ ∈ A) (he₀ : e₀ ∈ V)
    (he : f e₀ = h a₀) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ A ∧ MapsTo ψ A V ∧ (∀ a ∈ A, f (ψ a) = h a) ∧ ψ a₀ = e₀ := by
  classical
  set p : V → U := hVU.restrict f V U with hp
  have hpc : Continuous p := hfc.continuousOn.mapsToRestrict hVU
  have hpv : ∀ v : V, ((p v : U) : ℂ) = f v := fun v => rfl
  have hpo : IsOpenMap p := by
    intro O hO
    have h1 : IsOpen (f '' (Subtype.val '' O)) := hfo _ (hV.isOpenMap_subtype_val _ hO)
    have h2 : p '' O = Subtype.val ⁻¹' (f '' (Subtype.val '' O)) := by
      ext u; constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩; exact ⟨v, hv, Subtype.ext h⟩
    rw [h2]; exact h1.preimage continuous_subtype_val
  have hpcl : IsClosedMap p := by
    intro C hC
    have h1 : IsClosed (f '' closure (Subtype.val '' C)) := hfcl _ isClosed_closure
    have h2 : p '' C = Subtype.val ⁻¹' (f '' closure (Subtype.val '' C)) := by
      ext u; constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, subset_closure ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨w, hw, h⟩
        have hwV : w ∈ V := hcl w (closure_mono (by rintro _ ⟨v, -, rfl⟩; exact v.2) hw)
          (by rw [h]; exact u.2)
        refine ⟨⟨w, hwV⟩, ?_, Subtype.ext h⟩
        have h3 : (⟨w, hwV⟩ : V) ∈ closure C := by
          rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]; exact hw
        rwa [hC.closure_eq] at h3
    rw [h2]; exact h1.preimage continuous_subtype_val
  have hcov : IsCoveringMapOn p (Subtype.val ⁻¹' s) := by
    refine hpcl.isCoveringMapOn_of_isLocalHomeomorphOn (fun u _ => ?_) ?_
    · refine Finite.of_finite_image ((hfin u).subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨v, hv, rfl⟩
      exact congrArg Subtype.val hv
    · rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
      intro v hv
      obtain ⟨f', hf', hd⟩ := hloc v v.2 hv
      set e := (hd.hasStrictFDerivAt_equiv hf').toOpenPartialHomeomorph f with he
      have hve : (v : ℂ) ∈ e.source :=
        (hd.hasStrictFDerivAt_equiv hf').mem_toOpenPartialHomeomorph_source
      have hef : ∀ z, e z = f z := fun z => by
        rw [he, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
      refine ⟨Subtype.val ⁻¹' e.source,
        (e.open_source.preimage continuous_subtype_val).mem_nhds hve, ?_⟩
      refine .of_continuous_injective_isOpenMap (hpc.comp continuous_subtype_val) ?_ ?_
      · intro a b hab
        have h1 : f (a : V) = f (b : V) := congrArg Subtype.val hab
        have h2 : ((a : V) : ℂ) = (b : V) := e.injOn a.2 b.2 (by rw [hef, hef, h1])
        exact Subtype.ext (Subtype.ext h2)
      · exact hpo.comp (e.open_source.preimage continuous_subtype_val).isOpenMap_subtype_val
  have : ContractibleSpace A := hA.contractibleSpace ⟨a₀, ha₀⟩
  have : LocallyPathConnectedSpace A := hAo.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨fun a : A => ⟨h a, hhU a.2⟩, hh.domRestrict.subtype_mk _⟩ : C(A, U)) (a₀ := ⟨a₀, ha₀⟩)
    (e₀ := ⟨e₀, he₀⟩) (Subtype.ext he) (fun a => hhs a.2)
  refine ⟨fun z => if hz : z ∈ A then (F ⟨z, hz⟩ : ℂ) else 0, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun a => ?_
    simp
  · intro a ha; simp [ha]
  · intro a ha
    have h1 := congrArg Subtype.val (congrFun hF ⟨a, ha⟩)
    simp only [dite_eq_left ha]
    exact h1
  · simp [ha₀, hF0]

/-- Lifts through a map that is a local homeomorphism along them are unique. -/
private lemma lift_unique {f : ℂ → ℂ} {A : Set ℂ} (hA : IsPreconnected A) {ψ₁ ψ₂ : ℂ → ℂ}
    (h1 : ContinuousOn ψ₁ A) (h2 : ContinuousOn ψ₂ A)
    (hloc : ∀ a ∈ A, ∃ f', f' ≠ 0 ∧ HasStrictDerivAt f f' (ψ₁ a))
    (heq : ∀ a ∈ A, f (ψ₁ a) = f (ψ₂ a)) {a₀ : ℂ} (ha₀ : a₀ ∈ A) (h0 : ψ₁ a₀ = ψ₂ a₀) :
    EqOn ψ₁ ψ₂ A := by
  have h3 : ∀ a ∈ A, ψ₁ a = ψ₂ a → ∀ᶠ b in 𝓝[A] a, ψ₁ b = ψ₂ b := by
    intro a ha hab
    obtain ⟨f', hf', hd⟩ := hloc a ha
    obtain ⟨L, hinj⟩ : ∃ L : ℂ → ℂ, ∀ᶠ x in 𝓝 (ψ₁ a), L (f x) = x :=
      ⟨_, (hd.hasStrictFDerivAt_equiv hf').eventually_left_inverse⟩
    have t1 := (h1 a ha).eventually hinj
    have t2 : ∀ᶠ b in 𝓝[A] a, L (f (ψ₂ b)) = ψ₂ b := by
      rw [hab] at hinj
      exact (h2 a ha).eventually hinj
    filter_upwards [t1, t2, self_mem_nhdsWithin] with b hb1 hb2 hb
    rw [← hb1, ← hb2, heq b hb]
  have hpre := isPreconnected_iff_preconnectedSpace.1 hA
  set Z : Set A := {a | ψ₁ a = ψ₂ a} with hZ
  have hZc : IsClosed Z := isClosed_eq h1.domRestrict h2.domRestrict
  have hZo : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have := h3 a a.2 ha
    exact preimage_coe_mem_nhds_subtype.2 this
  have huniv : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨⟨a₀, ha₀⟩, h0⟩
  intro a ha
  have : (⟨a, ha⟩ : A) ∈ Z := huniv ▸ mem_univ _
  exact this

/-- A continuous lift of a holomorphic map is holomorphic away from critical points. -/
private lemma lift_diff {f h ψ : ℂ → ℂ} {z : ℂ} (hψ : ContinuousAt ψ z)
    (heq : ∀ᶠ w in 𝓝 z, f (ψ w) = h w) (hh : DifferentiableAt ℂ h z) {f' : ℂ} (hf' : f' ≠ 0)
    (hd : HasStrictDerivAt f f' (ψ z)) : DifferentiableAt ℂ ψ z := by
  have hinj := hψ.eventually (hd.hasStrictFDerivAt_equiv hf').eventually_left_inverse
  have h1 : DifferentiableAt ℂ (hd.localInverse f f' (ψ z) hf') (h z) := by
    rw [← heq.self_of_nhds]
    exact (hd.to_localInverse hf').hasDerivAt.differentiableAt
  refine (h1.comp z hh).congr_of_eventuallyEq ?_
  filter_upwards [heq, hinj] with w hw1 hw2
  rw [Function.comp, ← hw1]; exact hw2.symm

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

private lemma ev_isClosedMap (P : Polynomial ℂ) : IsClosedMap (ev P) := P.isClosedMap_eval

private lemma ev_fiber_finite (hP : 2 ≤ P.natDegree) (u : ℂ) : (ev P ⁻¹' {u}).Finite := by
  have h1 : (P - Polynomial.C u) ≠ 0 := by
    intro h
    have : P = Polynomial.C u := sub_eq_zero.1 h
    rw [this, Polynomial.natDegree_C] at hP; omega
  refine ((P - Polynomial.C u).roots.toFinset.finite_toSet).subset fun z hz => ?_
  have hz' : P.eval z = u := hz
  simp [h1, hz']

private lemma ev_strict (P : Polynomial ℂ) (w : ℂ) : HasStrictDerivAt (ev P)
    (P.derivative.eval w) w :=
  P.hasStrictDerivAt w

/-- The component of `P⁻ᵐ(B(Pᵐ x, r))` that contains `x`. -/
private noncomputable def W (P : Polynomial ℂ) (m : ℕ) (x : ℂ) (r : ℝ) : Set ℂ :=
  connectedComponentIn ((ev P)^[m] ⁻¹' ball ((ev P)^[m] x) r) x

private lemma mem_W (m : ℕ) (x : ℂ) {r : ℝ} (hr : 0 < r) : x ∈ W P m x r :=
  mem_connectedComponentIn (mem_ball_self hr)

private lemma isOpen_W (m : ℕ) (x : ℂ) (r : ℝ) : IsOpen (W P m x r) :=
  (isOpen_ball.preimage (evn_continuous P m)).connectedComponentIn

private lemma isPreconnected_W (m : ℕ) (x : ℂ) (r : ℝ) : IsPreconnected (W P m x r) :=
  isPreconnected_connectedComponentIn

private lemma W_maps {m : ℕ} {x : ℂ} {r : ℝ} {w : ℂ} (hw : w ∈ W P m x r) :
    dist ((ev P)^[m] w) ((ev P)^[m] x) < r := connectedComponentIn_subset _ _ hw

private lemma W_zero (x : ℂ) {r : ℝ} (hr : 0 < r) : W P 0 x r = ball x r := by
  have h : (ev P)^[0] ⁻¹' ball ((ev P)^[0] x) r = ball x r := by simp
  rw [W, h]
  exact (convex_ball x r).isPreconnected.connectedComponentIn (mem_ball_self hr)

private lemma subset_W {m : ℕ} {x : ℂ} {r : ℝ} {E : Set ℂ} (hE : IsPreconnected E) (hx : x ∈ E)
    (h : ∀ w ∈ E, dist ((ev P)^[m] w) ((ev P)^[m] x) < r) : E ⊆ W P m x r :=
  hE.subset_connectedComponentIn hx h

private lemma W_mono {m : ℕ} {x : ℂ} {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') :
    W P m x r ⊆ W P m x r' :=
  subset_W (isPreconnected_W m x r) (mem_W m x hr) fun _ hw => (W_maps hw).trans_le h

private lemma evn_isOpenMap (hP : 2 ≤ P.natDegree) (m : ℕ) : IsOpenMap (ev P)^[m] := by
  induction m with
  | zero => exact IsOpenMap.id
  | succ m ih => rw [Function.iterate_succ]; exact ih.comp (ev_isOpenMap hP)

private lemma evn_isClosedMap (P : Polynomial ℂ) (m : ℕ) : IsClosedMap (ev P)^[m] := by
  induction m with
  | zero => exact IsClosedMap.id
  | succ m ih => rw [Function.iterate_succ]; exact ih.comp (ev_isClosedMap P)

private lemma W_image_iter (hP : 2 ≤ P.natDegree) (m : ℕ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    (ev P)^[m] '' W P m x r = ball ((ev P)^[m] x) r :=
  image_cc (evn_continuous P m) (evn_isOpenMap hP m) (evn_isClosedMap P m) isOpen_ball
    (convex_ball _ _).isPreconnected (mem_ball_self hr)

private lemma W_succ (m : ℕ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    W P (m + 1) x r = connectedComponentIn (ev P ⁻¹' W P m (ev P x) r) x := by
  apply subset_antisymm
  · refine (isPreconnected_W _ _ _).subset_connectedComponentIn (mem_W _ _ hr) ?_
    have h1 : ev P '' W P (m + 1) x r ⊆ W P m (ev P x) r := by
      refine subset_W ((isPreconnected_W _ _ _).image _ (ev_continuous P).continuousOn)
        (mem_image_of_mem _ (mem_W _ _ hr)) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact W_maps (m := m + 1) hw
    exact image_subset_iff.1 h1
  · refine subset_W isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (mem_W m (ev P x) hr)) fun w hw => ?_
    have h2 : ev P w ∈ W P m (ev P x) r :=
      connectedComponentIn_subset (ev P ⁻¹' W P m (ev P x) r) x hw
    have h3 := W_maps (m := m) h2
    exact h3

private lemma W_image (hP : 2 ≤ P.natDegree) (m : ℕ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ev P '' W P (m + 1) x r = W P m (ev P x) r := by
  rw [W_succ m x hr]
  exact image_cc (ev_continuous P) (ev_isOpenMap hP) (ev_isClosedMap P) (isOpen_W _ _ _)
    (isPreconnected_W _ _ _) (mem_W _ _ hr)

private lemma W_image_add (hP : 2 ≤ P.natDegree) (m i : ℕ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    (ev P)^[i] '' W P (m + i) x r = W P m ((ev P)^[i] x) r := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ, image_comp, ← add_assoc, W_image hP _ x hr, ih]
    rfl

/-- Components of iterated preimages of bounded sets are bounded. -/
private lemma W_bounded (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (m : ℕ) (x : ℂ) (r : ℝ) :
    ∃ R : ℝ, ∀ w ∈ W P m x r, ‖w‖ ≤ R := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall ((ev P)^[m] x) r).image hG.cont).bddAbove
  obtain ⟨R, -, hR⟩ := green_bdd hG (max B 0)
  refine ⟨R, fun w hw => hR w ?_⟩
  have h1 := hB (mem_image_of_mem _ (mem_closedBall.2 (W_maps hw).le))
  rw [hG.eqn] at h1
  have h2 : (1 : ℝ) ≤ (P.natDegree : ℝ) ^ m := one_le_pow₀ (by linarith [degree_two hP])
  have := hG.nonneg w
  exact le_max_of_le_left (by nlinarith)

end

/-! ### Charts of pullbacks -/

section

/-- `φ` maps the unit disc biholomorphically onto `V` and `0` to `x`. -/
private structure IsChart (φ : ℂ → ℂ) (V : Set ℂ) (x : ℂ) : Prop where
  diff : DifferentiableOn ℂ φ (ball 0 1)
  inj : InjOn φ (ball 0 1)
  image : φ '' ball 0 1 = V
  zero : φ 0 = x

variable {φ : ℂ → ℂ} {V U : Set ℂ} {x : ℂ}

private lemma IsChart.maps (h : IsChart φ V x) {z : ℂ} (hz : ‖z‖ < 1) : φ z ∈ V :=
  h.image ▸ mem_image_of_mem φ (mem_ball_zero_iff.2 hz)

private lemma IsChart.exists_of_mem (h : IsChart φ V x) {w : ℂ} (hw : w ∈ V) :
    ∃ z, ‖z‖ < 1 ∧ φ z = w := by
  rw [← h.image] at hw
  obtain ⟨z, hz, h⟩ := hw
  exact ⟨z, mem_ball_zero_iff.1 hz, h⟩

/-- The inverse of a chart is continuous. -/
private lemma IsChart.tendsto_inv (h : IsChart φ V x) {z : ℕ → ℂ} {b : ℂ} (hz : ∀ k, ‖z k‖ < 1)
    (hb : ‖b‖ < 1) (hlim : Tendsto (fun k => φ (z k)) atTop (𝓝 (φ b))) :
    Tendsto z atTop (𝓝 b) := by
  have hb' : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hb
  rw [_root_.tendsto_nhds]
  intro N hN hbN
  have h1 : IsOpen (φ '' (N ∩ ball 0 1)) :=
    Complex.isOpen_image_of_injOn (hN.inter isOpen_ball)
      (h.diff.mono inter_subset_right) (h.inj.mono inter_subset_right)
  have h2 := hlim.eventually (h1.mem_nhds ⟨b, ⟨hbN, hb'⟩, rfl⟩)
  filter_upwards [h2] with k hk
  obtain ⟨w, ⟨hwN, hwb⟩, hw⟩ := hk
  have h3 := h.inj hwb (mem_ball_zero_iff.2 (hz k)) hw
  change z k ∈ N
  rwa [← h3]

/-- A criterion for an injective holomorphic map of the disc to fill a connected set. -/
private lemma chart_surj (hV : IsPreconnected V) {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) (hmaps : ∀ z, ‖z‖ < 1 → ψ z ∈ V)
    (hprop : ∀ z : ℕ → ℂ, (∀ k, ‖z k‖ < 1) → ∀ w ∈ V, Tendsto (fun k => ψ (z k)) atTop (𝓝 w) →
      ∃ b, ‖b‖ < 1 ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun k => z (σ k)) atTop (𝓝 b)) :
    ψ '' ball 0 1 = V := by
  have hsub : ψ '' ball 0 1 ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩; exact hmaps z (mem_ball_zero_iff.1 hz)
  refine subset_antisymm hsub ?_
  have ho : IsOpen (ψ '' ball 0 1) :=
    Complex.isOpen_image_of_injOn isOpen_ball hψ hinj
  have h0 : ψ 0 ∈ ψ '' ball 0 1 := mem_image_of_mem _ (mem_ball_self one_pos)
  refine hV.subset_of_closure_inter_subset ho ⟨ψ 0, hsub h0, h0⟩ ?_
  rintro w ⟨hw, hwV⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hw
  choose z hz hzu using hu
  obtain ⟨b, hb, σ, hσ, hzb⟩ := hprop z (fun k => mem_ball_zero_iff.1 (hz k)) w hwV
    (hlim.congr fun k => (hzu k).symm)
  have hb' : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hb
  have h1 : Tendsto (fun k => ψ (z (σ k))) atTop (𝓝 (ψ b)) :=
    ((hψ.differentiableAt (isOpen_ball.mem_nhds hb')).continuousAt.tendsto).comp hzb
  have h2 : Tendsto (fun k => ψ (z (σ k))) atTop (𝓝 w) :=
    (hlim.comp hσ.tendsto_atTop).congr fun k => (hzu (σ k)).symm
  exact ⟨b, hb', tendsto_nhds_unique h1 h2⟩

variable {P : Polynomial ℂ}

/-- The chart of a component without critical points. -/
private lemma chart_unbranched (hP : 2 ≤ P.natDegree) (hU : IsOpen U)
    (hφ : IsChart φ U (ev P x))
    (hcrit : ∀ w ∈ connectedComponentIn (ev P ⁻¹' U) x, P.derivative.eval w ≠ 0) :
    ∃ ψ, IsChart ψ (connectedComponentIn (ev P ⁻¹' U) x) x ∧
      ∀ z, ‖z‖ < 1 → ev P (ψ z) = φ z := by
  have hxU : ev P x ∈ U := by rw [← hφ.zero]; exact hφ.maps (by simp)
  have hVo : IsOpen (connectedComponentIn (ev P ⁻¹' U) x) :=
    (hU.preimage (ev_continuous P)).connectedComponentIn
  obtain ⟨ψ, h1, h2, h3, h4⟩ := lift_general (U := U) (ev_continuous P) (ev_isOpenMap hP)
    (ev_isClosedMap P) hVo (fun w hw => connectedComponentIn_subset (ev P ⁻¹' U) x hw)
    (fun w hw hwU => mem_cc_of_closure hxU hw hwU) (ev_fiber_finite hP) (s := univ)
    (fun w hw _ => ⟨_, hcrit w hw, ev_strict P w⟩) (convex_ball (0 : ℂ) 1) isOpen_ball
    hφ.diff.continuousOn (fun z hz => hφ.maps (mem_ball_zero_iff.1 hz)) (fun _ _ => mem_univ _)
    (mem_ball_self one_pos) (mem_connectedComponentIn hxU) hφ.zero.symm
  have hd : DifferentiableOn ℂ ψ (ball 0 1) := fun z hz =>
    (lift_diff (h1.continuousAt (isOpen_ball.mem_nhds hz))
      (by filter_upwards [isOpen_ball.mem_nhds hz] with w hw using h3 w hw)
      (hφ.diff.differentiableAt (isOpen_ball.mem_nhds hz)) (hcrit _ (h2 hz))
      (ev_strict P _)).differentiableWithinAt
  have hinj : InjOn ψ (ball 0 1) := fun a ha b hb hab =>
    hφ.inj ha hb (by rw [← h3 a ha, ← h3 b hb, hab])
  refine ⟨ψ, ⟨hd, hinj, ?_, h4⟩, fun z hz => h3 z (mem_ball_zero_iff.2 hz)⟩
  refine chart_surj isPreconnected_connectedComponentIn hd hinj
    (fun z hz => h2 (mem_ball_zero_iff.2 hz)) fun z hz w hw hlim => ?_
  have hwU : ev P w ∈ U := connectedComponentIn_subset (ev P ⁻¹' U) x hw
  obtain ⟨b, hb, hbw⟩ := hφ.exists_of_mem hwU
  refine ⟨b, hb, id, strictMono_id, hφ.tendsto_inv hz hb ?_⟩
  rw [hbw]
  exact (((ev_continuous P).tendsto w).comp hlim).congr fun k =>
    h3 _ (mem_ball_zero_iff.2 (hz k))

/-- Disc automorphisms. -/
private noncomputable def mob (a z : ℂ) : ℂ := (z + a) / (1 + (starRingEnd ℂ) a * z)

private lemma mob_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 + (starRingEnd ℂ) a * z ≠ 0 := by
  intro h
  have h1 : ‖(starRingEnd ℂ) a * z‖ = 1 := by
    rw [show (starRingEnd ℂ) a * z = -1 by linear_combination h, norm_neg, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

private lemma mob_norm_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  have h0 := mob_den ha hz
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 h0), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  have h1 : a.re * a.re + a.im * a.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have h2 : z.re * z.re + z.im * z.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

private lemma mob_zero (a : ℂ) : mob a 0 = a := by simp [mob]

private lemma mob_neg_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob (-a) (mob a z) = z := by
  have h0 := mob_den ha hz
  have h1 : 1 - (starRingEnd ℂ) a * a ≠ 0 := by
    have := mob_den (a := -a) (z := a) (by rwa [norm_neg]) ha
    simpa [sub_eq_add_neg] using this
  have h2 : 1 + (starRingEnd ℂ) (-a) * mob a z =
      (1 - (starRingEnd ℂ) a * a) / (1 + (starRingEnd ℂ) a * z) := by
    rw [mob, map_neg, eq_div_iff h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0]; ring
  have h3 : mob a z + -a = z * (1 - (starRingEnd ℂ) a * a) / (1 + (starRingEnd ℂ) a * z) := by
    rw [mob, eq_div_iff h0, add_mul, div_mul_cancel₀ _ h0]; ring
  rw [mob, h2, h3, div_div_div_cancel_right₀ h0, mul_div_cancel_right₀ _ h1]

private lemma mob_mob_neg {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob a (mob (-a) z) = z := by
  have := mob_neg_mob (a := -a) (z := z) (by rwa [norm_neg]) hz
  rwa [neg_neg] at this

private lemma mob_diff {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (mob a) (ball 0 1) := by
  intro z hz
  have h0 := mob_den ha (mem_ball_zero_iff.1 hz)
  exact (((differentiableAt_id.add_const a).div ((differentiableAt_id.const_mul _).const_add 1)
    h0)).differentiableWithinAt

/-- Recentring a chart. -/
private lemma IsChart.recentre (h : IsChart φ V x) {a : ℂ} (ha : ‖a‖ < 1) :
    IsChart (φ ∘ mob a) V (φ a) where
  diff := h.diff.comp (mob_diff ha) fun z hz =>
    mem_ball_zero_iff.2 (mob_norm_lt ha (mem_ball_zero_iff.1 hz))
  inj := by
    intro z hz w hw hzw
    rw [mem_ball_zero_iff] at hz hw
    have h1 := h.inj (mem_ball_zero_iff.2 (mob_norm_lt ha hz))
      (mem_ball_zero_iff.2 (mob_norm_lt ha hw)) hzw
    rw [← mob_neg_mob ha hz, h1, mob_neg_mob ha hw]
  image := by
    refine subset_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩; exact h.maps (mob_norm_lt ha (mem_ball_zero_iff.1 hz))
    · obtain ⟨z, hz, rfl⟩ := h.exists_of_mem hw
      refine ⟨mob (-a) z, mem_ball_zero_iff.2 (mob_norm_lt (by rwa [norm_neg]) hz), ?_⟩
      rw [Function.comp, mob_mob_neg ha hz]
  zero := by rw [Function.comp, mob_zero]

end

/-! ### Charts through a critical point -/

section

/-- A holomorphic root of a nonvanishing germ. -/
private lemma exists_root {q : ℂ → ℂ} {a : ℂ} (hq : AnalyticAt ℂ q a) (h0 : q a ≠ 0) {μ : ℕ}
    (hμ : μ ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧ ∀ z, r z ^ μ = q z := by
  refine ⟨fun z => q a ^ ((μ : ℂ)⁻¹) * (q z / q a) ^ ((μ : ℂ)⁻¹), ?_, ?_, fun z => ?_⟩
  · refine analyticAt_const.mul ((hq.div analyticAt_const h0).cpow analyticAt_const ?_)
    change q a / q a ∈ Complex.slitPlane
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  · change q a ^ ((μ : ℂ)⁻¹) * (q a / q a) ^ ((μ : ℂ)⁻¹) ≠ 0
    rw [div_self h0, Complex.one_cpow, mul_one]
    intro h
    have := Complex.cpow_nat_inv_pow (q a) hμ
    rw [h, zero_pow hμ] at this
    exact h0 this.symm
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hμ, Complex.cpow_nat_inv_pow _ hμ,
      mul_div_cancel₀ _ h0]

variable {P : Polynomial ℂ} {φ : ℂ → ℂ} {V U : Set ℂ} {x : ℂ}

/-- The local branched lift at a point. -/
private lemma local_branched (hP : 2 ≤ P.natDegree) {c : ℂ} (hφ : IsChart φ U (ev P c)) :
    ∃ μ : ℕ, 1 ≤ μ ∧ μ ≤ P.natDegree ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ l : ℂ → ℂ,
      ContinuousOn l (ball 0 ρ) ∧ InjOn l (ball 0 ρ) ∧ l 0 = c ∧ DifferentiableAt ℂ l 0 ∧
      ∀ z ∈ ball (0 : ℂ) ρ, ev P (l z) = φ (z ^ μ) := by
  set v := ev P c with hv
  have hne : P - Polynomial.C v ≠ 0 := by
    intro h
    have : P = Polynomial.C v := sub_eq_zero.1 h
    rw [this, Polynomial.natDegree_C] at hP; omega
  have hroot : (P - Polynomial.C v).IsRoot c := by
    simp [Polynomial.IsRoot, hv, ev]
  set μ := (P - Polynomial.C v).rootMultiplicity c with hμ
  have hμ1 : 1 ≤ μ := (Polynomial.rootMultiplicity_pos hne).2 hroot
  have hμ0 : μ ≠ 0 := by omega
  obtain ⟨Q, hQ, hQc⟩ := (P - Polynomial.C v).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hne c
  rw [← hμ] at hQ
  have hμd : μ ≤ P.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd (Dvd.intro Q hQ.symm) hne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
      Polynomial.natDegree_sub_C] at h1
    exact h1
  have hQc' : Q.eval c ≠ 0 := fun h => hQc (Polynomial.dvd_iff_isRoot.2 h)
  have hPw : ∀ w, ev P w = v + (w - c) ^ μ * Q.eval w := by
    intro w
    have := congrArg (Polynomial.eval w) hQ
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X] at this
    rw [← this]; simp [ev]
  obtain ⟨r, hr, hr0, hrμ⟩ := exists_root (q := fun w => Q.eval w) (a := c)
    ((Q.differentiable.differentiableOn.analyticOnNhd isOpen_univ) c (mem_univ _)) hQc' hμ0
  -- the coordinate `k` with `P = v + k ^ μ`
  set k : ℂ → ℂ := fun w => (w - c) * r w with hk
  have hkμ : ∀ w, ev P w = v + k w ^ μ := fun w => by
    rw [hPw, hk]; simp only; rw [mul_pow, hrμ]
  have hkc : k c = 0 := by simp [hk]
  have hkan : AnalyticAt ℂ k c := (analyticAt_id.sub analyticAt_const).mul hr
  have hkd : HasStrictDerivAt k (r c) c := by
    have h1 : HasDerivAt k (1 * r c + (c - c) * deriv r c) c :=
      ((hasDerivAt_id c).sub_const c).mul hr.differentiableAt.hasDerivAt
    rw [sub_self, zero_mul, add_zero, one_mul] at h1
    have h2 := hkan.hasStrictDerivAt
    rwa [h1.deriv] at h2
  -- the coordinate `h` with `φ (z ^ μ) = v + h ^ μ`
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hφan : AnalyticAt ℂ φ 0 := hφ.diff.analyticAt hball
  set S := dslope φ 0 with hS
  have hSan : AnalyticAt ℂ S 0 :=
    ((Complex.differentiableOn_dslope hball).2 hφ.diff).analyticAt hball
  have hS0 : S 0 ≠ 0 := by
    rw [hS, dslope_same]
    exact Complex.deriv_ne_zero_of_injOn isOpen_ball hφ.diff hφ.inj (mem_ball_self one_pos)
  have hφS : ∀ u, φ u = v + u * S u := fun u => by
    have h1 := sub_smul_dslope φ 0 u
    rw [sub_zero, smul_eq_mul, hφ.zero] at h1
    rw [hS, h1]; ring
  obtain ⟨R, hR, hR0, hRμ⟩ := exists_root (q := fun z => S (z ^ μ)) (a := 0)
    (by
      have h1 : AnalyticAt ℂ (fun z : ℂ => z ^ μ) 0 := analyticAt_id.pow μ
      have h2 : AnalyticAt ℂ S ((fun z : ℂ => z ^ μ) 0) := by simpa [hμ0] using hSan
      exact AnalyticAt.comp (g := S) (f := fun z : ℂ => z ^ μ) (x := 0) h2 h1)
    (by simpa [hμ0] using hS0) hμ0
  set h : ℂ → ℂ := fun z => z * R z with hh
  have hhμ : ∀ z, φ (z ^ μ) = v + h z ^ μ := fun z => by
    rw [hφS, hh]; simp only; rw [mul_pow, hRμ]
  have hh0 : h 0 = 0 := by simp [hh]
  have hhd : HasStrictDerivAt h (R 0) 0 := by
    have h1 : HasDerivAt h (1 * R 0 + 0 * deriv R 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hR.differentiableAt.hasDerivAt
    rw [zero_mul, add_zero, one_mul] at h1
    have h2 : HasStrictDerivAt h (deriv h 0) 0 :=
      (analyticAt_id.mul hR : AnalyticAt ℂ (fun z => z * R z) 0).hasStrictDerivAt
    rwa [h1.deriv] at h2
  -- inverting `k`
  set L := hkd.localInverse k (r c) c hr0 with hL
  have hLd : HasStrictDerivAt L (r c)⁻¹ 0 := by
    have := hkd.to_localInverse hr0
    rwa [hkc] at this
  have hL0 : L 0 = c := by
    have := (hkd.hasStrictFDerivAt_equiv hr0).eventually_left_inverse.self_of_nhds
    rwa [hkc] at this
  have hLr : ∀ᶠ u in 𝓝 (0 : ℂ), k (L u) = u := by
    have := (hkd.hasStrictFDerivAt_equiv hr0).eventually_right_inverse
    rwa [hkc] at this
  have hld : HasStrictDerivAt (L ∘ h) ((r c)⁻¹ * R 0) 0 := by
    refine HasStrictDerivAt.comp (0 : ℂ) ?_ hhd
    rwa [hh0]
  have hl0 : (r c)⁻¹ * R 0 ≠ 0 := mul_ne_zero (inv_ne_zero hr0) hR0
  -- a good neighbourhood
  set e := (hld.hasStrictFDerivAt_equiv hl0).toOpenPartialHomeomorph (L ∘ h) with he
  have h0e : (0 : ℂ) ∈ e.source :=
    (hld.hasStrictFDerivAt_equiv hl0).mem_toOpenPartialHomeomorph_source
  have hef : ∀ z, e z = (L ∘ h) z := fun z => by
    rw [he, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.source ∧ k (L (h z)) = h z := by
    refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.source from
      e.open_source.mem_nhds h0e) ?_
    have := hhd.hasDerivAt.continuousAt.tendsto
    rw [hh0] at this
    exact this.eventually hLr
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨μ, hμ1, hμd, min ρ (1 / 2), by positivity,
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), L ∘ h, ?_, ?_, ?_,
    hld.hasDerivAt.differentiableAt, ?_⟩
  · have h1 : ContinuousOn (L ∘ h) e.source := e.continuousOn.congr fun z _ => (hef z).symm
    exact h1.mono fun z hz => (hρ' z (ball_subset_ball (min_le_left _ _) hz)).1
  · intro a ha b hb hab
    exact e.injOn (hρ' a (ball_subset_ball (min_le_left _ _) ha)).1
      (hρ' b (ball_subset_ball (min_le_left _ _) hb)).1 (by rw [hef, hef, hab])
  · rw [Function.comp, hh0, hL0]
  · intro z hz
    rw [Function.comp, hkμ, (hρ' z (ball_subset_ball (min_le_left _ _) hz)).2, hhμ]

/-- The chart of a component with a single critical point, centred at that point. -/
private lemma chart_center (hP : 2 ≤ P.natDegree) (hU : IsOpen U) {c : ℂ}
    (hφ : IsChart φ U (ev P c))
    (honly : ∀ w ∈ connectedComponentIn (ev P ⁻¹' U) c, P.derivative.eval w = 0 → w = c) :
    ∃ μ : ℕ, 1 ≤ μ ∧ μ ≤ P.natDegree ∧ ∃ ψ, IsChart ψ (connectedComponentIn (ev P ⁻¹' U) c) c ∧
      ∀ z, ‖z‖ < 1 → ev P (ψ z) = φ (z ^ μ) := by
  obtain ⟨μ, hμ1, hμd, ρ, hρ0, hρ1, l, hlc, hli, hl0, hld, hl⟩ := local_branched hP hφ
  have hμ0 : μ ≠ 0 := by omega
  refine ⟨μ, hμ1, hμd, ?_⟩
  set v := ev P c with hv
  have hcU : v ∈ U := by rw [← hφ.zero]; exact hφ.maps (by simp)
  set V := connectedComponentIn (ev P ⁻¹' U) c with hV
  have hcV : c ∈ V := mem_connectedComponentIn hcU
  have hVo : IsOpen V := (hU.preimage (ev_continuous P)).connectedComponentIn
  have hVU : MapsTo (ev P) V U := fun w hw => connectedComponentIn_subset (ev P ⁻¹' U) c hw
  have hpow : ∀ z : ℂ, ‖z‖ < 1 → ‖z ^ μ‖ < 1 := fun z hz => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hμ0
  have hφv : ∀ u : ℂ, ‖u‖ < 1 → φ u = v → u = 0 := fun u hu h =>
    hφ.inj (mem_ball_zero_iff.2 hu) (mem_ball_self one_pos) (by rw [h, hφ.zero])
  have hloc : ∀ w ∈ V, ev P w ≠ v → ∃ f', f' ≠ 0 ∧ HasStrictDerivAt (ev P) f' w := fun w hw h =>
    ⟨_, fun h0 => h (by rw [honly w hw h0]), ev_strict P w⟩
  have hlV : ∀ z ∈ ball (0 : ℂ) ρ, l z ∈ V := by
    have h1 : l '' ball 0 ρ ⊆ V := by
      refine ((convex_ball (0 : ℂ) ρ).isPreconnected.image l hlc).subset_connectedComponentIn
        ⟨0, mem_ball_self hρ0, hl0⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      change ev P (l z) ∈ U
      rw [hl z hz]
      exact hφ.maps (hpow z ((mem_ball_zero_iff.1 hz).trans hρ1))
    exact fun z hz => h1 (mem_image_of_mem l hz)
  -- the lift on the left half plane
  set A : Set ℂ := {ζ | ζ.re < 0} with hA
  have hAc : Convex ℝ A := convex_halfSpace_re_lt 0
  have hAo : IsOpen A := isOpen_lt Complex.continuous_re continuous_const
  have hexp : ∀ ζ ∈ A, ‖Complex.exp ζ‖ < 1 := fun ζ hζ => by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]; exact hζ
  set h : ℂ → ℂ := fun ζ => φ (Complex.exp ζ ^ μ) with hh
  have hhc : ContinuousOn h A :=
    hφ.diff.continuousOn.comp (Complex.continuous_exp.pow μ).continuousOn fun ζ hζ =>
      mem_ball_zero_iff.2 (hpow _ (hexp ζ hζ))
  have hhv : ∀ ζ ∈ A, h ζ ≠ v := fun ζ hζ h1 =>
    pow_ne_zero μ (Complex.exp_ne_zero ζ) (hφv _ (hpow _ (hexp ζ hζ)) h1)
  set ζ₀ : ℂ := ((Real.log (ρ / 2) : ℝ) : ℂ) with hζ₀
  have hζ₀e : Complex.exp ζ₀ = ((ρ / 2 : ℝ) : ℂ) := by
    rw [hζ₀, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  have hζ₀A : ζ₀ ∈ A := by
    change ζ₀.re < 0
    rw [hζ₀, Complex.ofReal_re]; exact Real.log_neg (by positivity) (by linarith)
  have hρ2 : ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  obtain ⟨Ψ, hΨc, hΨV, hΨ, hΨ0⟩ := lift_general (ev_continuous P) (ev_isOpenMap hP)
    (ev_isClosedMap P) hVo hVU (fun w hw hwU => mem_cc_of_closure hcU hw hwU)
    (ev_fiber_finite hP) (s := {v}ᶜ) (fun w hw hws => hloc w hw hws) hAc hAo hhc
    (fun ζ hζ => hφ.maps (hpow _ (hexp ζ hζ))) (fun ζ hζ => hhv ζ hζ) hζ₀A
    (hlV _ hρ2) (by rw [hl _ hρ2, hh]; simp only; rw [hζ₀e])
  have hΨloc : ∀ ζ ∈ A, ∃ f', f' ≠ 0 ∧ HasStrictDerivAt (ev P) f' (Ψ ζ) := fun ζ hζ =>
    hloc _ (hΨV hζ) (by rw [hΨ ζ hζ]; exact hhv ζ hζ)
  -- agreement with the local lift
  set A' : Set ℂ := {ζ | ζ.re < Real.log ρ} with hA'
  have hA'A : A' ⊆ A := fun ζ hζ => lt_trans hζ (Real.log_neg hρ0 hρ1)
  have hexp' : ∀ ζ ∈ A', Complex.exp ζ ∈ ball (0 : ℂ) ρ := fun ζ hζ => by
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hρ0]; exact hζ
  have hζ₀A' : ζ₀ ∈ A' := by
    change ζ₀.re < _
    rw [hζ₀, Complex.ofReal_re]; exact Real.log_lt_log (by positivity) (by linarith)
  have hagree : EqOn Ψ (fun ζ => l (Complex.exp ζ)) A' := by
    refine lift_unique (f := ev P) (convex_halfSpace_re_lt _).isPreconnected (hΨc.mono hA'A)
      (hlc.comp Complex.continuous_exp.continuousOn hexp') (fun ζ hζ => hΨloc ζ (hA'A hζ))
      (fun ζ hζ => ?_) hζ₀A' (by rw [hΨ0, hζ₀e])
    rw [hΨ ζ (hA'A hζ), hl _ (hexp' ζ hζ)]
  -- translations by imaginary periods
  have hper : ∀ θ : ℂ, θ.re = 0 → Complex.exp θ ^ μ = 1 → ∀ ζ₁ ∈ A, Ψ ζ₁ = Ψ (ζ₁ + θ) →
      ∀ ζ ∈ A, Ψ ζ = Ψ (ζ + θ) := by
    intro θ hθ hθμ ζ₁ hζ₁ h1
    have hAθ : ∀ ζ ∈ A, ζ + θ ∈ A := fun ζ hζ => by
      change (ζ + θ).re < 0
      rw [Complex.add_re, hθ, add_zero]; exact hζ
    refine lift_unique (f := ev P) hAc.isPreconnected hΨc
      (hΨc.comp (continuous_id.add continuous_const).continuousOn hAθ) hΨloc
      (fun ζ hζ => ?_) hζ₁ h1
    rw [hΨ ζ hζ, hΨ _ (hAθ ζ hζ), hh]
    simp only
    rw [Complex.exp_add, mul_pow, hθμ, mul_one]
  have hexpeq : ∀ ζ ∈ A, ∀ ζ' ∈ A, Complex.exp ζ = Complex.exp ζ' → Ψ ζ = Ψ ζ' := by
    intro ζ hζ ζ' hζ' h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1.symm
    have h2 : Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I n
    have h3 : ((n : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by simp
    have h4 : ζ₀ + (n : ℂ) * (2 * Real.pi * Complex.I) ∈ A' := by
      change (ζ₀ + _).re < _
      rw [Complex.add_re, h3, add_zero]; exact hζ₀A'
    have h5 := hper _ h3 (by rw [h2, one_pow]) ζ₀ hζ₀A (by
      rw [hagree hζ₀A', hagree h4]
      simp only
      rw [Complex.exp_add, h2, mul_one]) ζ hζ
    rw [h5, hn]
  -- the chart
  have hlogA : ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 → Complex.log z ∈ A := fun z hz hz0 => by
    change (Complex.log z).re < 0
    rw [Complex.log_re]; exact Real.log_neg (norm_pos_iff.2 hz0) hz
  set ψ : ℂ → ℂ := fun z => if z = 0 then c else Ψ (Complex.log z) with hψ
  have hψ0 : ψ 0 = c := by simp [hψ]
  have hψne : ∀ z, z ≠ 0 → ψ z = Ψ (Complex.log z) := fun z hz => by simp [hψ, hz]
  have hψexp : ∀ ζ ∈ A, ψ (Complex.exp ζ) = Ψ ζ := fun ζ hζ => by
    rw [hψne _ (Complex.exp_ne_zero ζ)]
    exact hexpeq _ (hlogA _ (hexp ζ hζ) (Complex.exp_ne_zero ζ)) _ hζ
      (Complex.exp_log (Complex.exp_ne_zero ζ))
  have hψf : ∀ z, ‖z‖ < 1 → ev P (ψ z) = φ (z ^ μ) := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hψ0, zero_pow hμ0, hφ.zero]
    · rw [hψne z hz0, hΨ _ (hlogA z hz hz0), hh]
      simp only
      rw [Complex.exp_log hz0]
  have hψV : ∀ z, ‖z‖ < 1 → ψ z ∈ V := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hψ0]; exact hcV
    · rw [hψne z hz0]; exact hΨV (hlogA z hz hz0)
  have hψl : ∀ z ∈ ball (0 : ℂ) ρ, ψ z = l z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hψ0, hl0]
    · rw [hψne z hz0]
      have h1 : Complex.log z ∈ A' := by
        change (Complex.log z).re < _
        rw [Complex.log_re]
        exact Real.log_lt_log (norm_pos_iff.2 hz0) (mem_ball_zero_iff.1 hz)
      rw [hagree h1]; simp only; rw [Complex.exp_log hz0]
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hz1 := mem_ball_zero_iff.1 hz
    by_cases hz0 : z = 0
    · rw [hz0]
      refine hld.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with w hw using hψl w hw
    · have hne := isOpen_ne.mem_nhds hz0
      have hsec : ContinuousAt (fun w => Complex.log z + Complex.log (w / z)) z := by
        refine continuousAt_const.add ((continuousAt_id.div_const z).clog ?_)
        rw [id, div_self hz0]; exact Complex.one_mem_slitPlane
      have hsec0 : Complex.log z + Complex.log (z / z) = Complex.log z := by
        rw [div_self hz0, Complex.log_one, add_zero]
      have hcont : ContinuousAt ψ z := by
        have h1 : ContinuousAt (fun w => Ψ (Complex.log z + Complex.log (w / z))) z := by
          refine ContinuousAt.comp (g := Ψ) ?_ hsec
          rw [hsec0]
          exact hΨc.continuousAt (hAo.mem_nhds (hlogA z hz1 hz0))
        refine h1.congr ?_
        have h2 : ∀ᶠ w in 𝓝 z, Complex.log z + Complex.log (w / z) ∈ A := by
          refine hsec.eventually (hAo.mem_nhds ?_)
          change Complex.log z + Complex.log (z / z) ∈ A
          rw [hsec0]; exact hlogA z hz1 hz0
        filter_upwards [h2, hne] with w hw hw0
        rw [← hψexp _ hw, Complex.exp_add, Complex.exp_log hz0,
          Complex.exp_log (div_ne_zero hw0 hz0), mul_div_cancel₀ _ hz0]
      have h3 : ev P (ψ z) ≠ v := by
        rw [hψf z hz1]
        exact fun h1 => pow_ne_zero μ hz0 (hφv _ (hpow z hz1) h1)
      obtain ⟨f', hf', hd⟩ := hloc _ (hψV z hz1) h3
      refine lift_diff hcont (h := fun w => φ (w ^ μ)) ?_ ?_ hf' hd
      · filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hψf w (mem_ball_zero_iff.1 hw)
      · refine DifferentiableAt.comp z (g := φ) ?_ (differentiableAt_id.pow μ)
        exact hφ.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hpow z hz1)))
  have hψi : InjOn ψ (ball 0 1) := by
    intro z hz w hw hzw
    rw [mem_ball_zero_iff] at hz hw
    have h1 : z ^ μ = w ^ μ := hφ.inj (mem_ball_zero_iff.2 (hpow z hz))
      (mem_ball_zero_iff.2 (hpow w hw)) (by rw [← hψf z hz, ← hψf w hw, hzw])
    by_cases hz0 : z = 0
    · rw [hz0, zero_pow hμ0] at h1
      rw [hz0, eq_comm]; exact pow_eq_zero_iff hμ0 |>.1 h1.symm
    · have hw0 : w ≠ 0 := by
        rintro rfl
        rw [zero_pow hμ0] at h1
        exact hz0 (pow_eq_zero_iff hμ0 |>.1 h1)
      set θ := Complex.log w - Complex.log z with hθ
      have h2 : ‖z‖ = ‖w‖ := by
        have := congrArg norm h1
        rw [norm_pow, norm_pow] at this
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hμ0).1 this
      have h3 : θ.re = 0 := by
        rw [hθ, Complex.sub_re, Complex.log_re, Complex.log_re, h2, sub_self]
      have h4 : Complex.exp θ = w / z := by
        rw [hθ, Complex.exp_sub, Complex.exp_log hw0, Complex.exp_log hz0]
      have h5 : Complex.exp θ ^ μ = 1 := by
        rw [h4, div_pow, ← h1, div_self (pow_ne_zero _ hz0)]
      have h6 := hper θ h3 h5 (Complex.log z) (hlogA z hz hz0) (by
        rw [← hψne z hz0, hθ, add_sub_cancel, ← hψne w hw0, hzw]) ζ₀ hζ₀A
      have h7 : ζ₀ + θ ∈ A' := by
        change (ζ₀ + θ).re < _
        rw [Complex.add_re, h3, add_zero]; exact hζ₀A'
      rw [hagree hζ₀A', hagree h7] at h6
      have h8 := hli (hexp' _ hζ₀A') (hexp' _ h7) h6
      rw [Complex.exp_add] at h8
      have h9 : Complex.exp θ = 1 := by
        have h10 := Complex.exp_ne_zero ζ₀
        exact mul_left_cancel₀ h10 (by rw [mul_one]; exact h8.symm)
      rw [h4, div_eq_one_iff_eq hz0] at h9
      exact h9.symm
  refine ⟨ψ, ⟨hψd, hψi, ?_, hψ0⟩, hψf⟩
  refine chart_surj isPreconnected_connectedComponentIn hψd hψi hψV fun z hz w hw hlim => ?_
  obtain ⟨b, hb, hbw⟩ := hφ.exists_of_mem (hVU hw)
  have h1 : Tendsto (fun k => z k ^ μ) atTop (𝓝 b) := by
    refine hφ.tendsto_inv (fun k => hpow _ (hz k)) hb ?_
    rw [hbw]
    exact (((ev_continuous P).tendsto w).comp hlim).congr fun k => hψf _ (hz k)
  obtain ⟨a, -, σ, hσ, hσa⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (fun k => mem_closedBall_zero_iff.2 (hz k).le)
  refine ⟨a, ?_, σ, hσ, hσa⟩
  have h2 : a ^ μ = b := tendsto_nhds_unique (hσa.pow μ) (h1.comp hσ.tendsto_atTop)
  have h3 : ‖a‖ ^ μ < 1 := by rw [← norm_pow, h2]; exact hb
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hμ0).1 h3

/-- The chart of a component with a single critical point. -/
private lemma chart_branched (hP : 2 ≤ P.natDegree) (hU : IsOpen U) {x c : ℂ}
    (hφ : IsChart φ U (ev P x))
    (hc : c ∈ connectedComponentIn (ev P ⁻¹' U) x)
    (honly : ∀ w ∈ connectedComponentIn (ev P ⁻¹' U) x, P.derivative.eval w = 0 → w = c) :
    ∃ μ : ℕ, 1 ≤ μ ∧ μ ≤ P.natDegree ∧ ∃ b : ℂ, ‖b‖ < 1 ∧
      ∃ ψ, IsChart ψ (connectedComponentIn (ev P ⁻¹' U) x) x ∧
      ∀ z, ‖z‖ < 1 → ev P (ψ z) = φ (mob (-(b ^ μ)) (mob b z ^ μ)) := by
  have hVc := connectedComponentIn_eq hc
  have hxU : ev P x ∈ U := by rw [← hφ.zero]; exact hφ.maps (by simp)
  obtain ⟨a, ha, haφ⟩ := hφ.exists_of_mem (connectedComponentIn_subset (ev P ⁻¹' U) x hc)
  have hΦ : IsChart (φ ∘ mob a) U (ev P c) := haφ ▸ hφ.recentre ha
  rw [hVc] at honly
  obtain ⟨μ, hμ1, hμd, ψ₀, hψ₀, hψ₀f⟩ := chart_center hP hU hΦ honly
  rw [← hVc] at hψ₀
  obtain ⟨b, hb, hbx⟩ := hψ₀.exists_of_mem (mem_connectedComponentIn hxU)
  have hμ0 : μ ≠ 0 := by omega
  have hbμ : ‖b ^ μ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb hμ0
  have hab : a = -(b ^ μ) := by
    have h1 : φ (mob a (b ^ μ)) = φ 0 := by
      rw [hφ.zero, ← hbx, hψ₀f b hb]; rfl
    have h2 := hφ.inj (mem_ball_zero_iff.2 (mob_norm_lt ha hbμ)) (mem_ball_self one_pos) h1
    rw [mob, div_eq_zero_iff, or_iff_left (mob_den ha hbμ)] at h2
    linear_combination h2
  refine ⟨μ, hμ1, hμd, b, hb, ψ₀ ∘ mob b, hbx ▸ hψ₀.recentre hb, fun z hz => ?_⟩
  rw [Function.comp, hψ₀f _ (mob_norm_lt hb hz), ← hab]; rfl

end

/-! ### Hyperbolic control through a critical point -/

section

/-- The hyperbolic radius (up to a factor) of a Euclidean radius. -/
private noncomputable def hyp (s : ℝ) : ℝ := Real.log ((1 + s) / (1 - s))

/-- The loss of control in the radius at a branched step. -/
private noncomputable def theta (d : ℕ) (s : ℝ) : ℝ :=
  (Real.exp (d * (2 * hyp (s ^ (1 / (d : ℝ))))) - 1) /
    (Real.exp (d * (2 * hyp (s ^ (1 / (d : ℝ))))) + 1)

private lemma hyp_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : 0 < hyp s :=
  Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))

private lemma hyp_nonneg {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) : 0 ≤ hyp s :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

private lemma hyp_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) : hyp s ≤ hyp t := by
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma le_of_hyp_le {s E : ℝ} (hs1 : s < 1) (hs : 0 ≤ s) (h : hyp s ≤ E) :
    s ≤ (Real.exp E - 1) / (Real.exp E + 1) := by
  have h1 : (1 + s) / (1 - s) ≤ Real.exp E :=
    (Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith))).1 h
  rw [div_le_iff₀ (by linarith)] at h1
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma root_mem {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < s ^ (1 / (d : ℝ)) ∧ s ^ (1 / (d : ℝ)) < 1 :=
  ⟨Real.rpow_pos_of_pos hs _, Real.rpow_lt_one hs.le hs1
    (by have : (0 : ℝ) < d := by exact_mod_cast hd
        positivity)⟩

private lemma theta_mem {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < theta d s ∧ theta d s < 1 := by
  obtain ⟨h1, h2⟩ := root_mem hd hs hs1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h3 : 0 < (d : ℝ) * (2 * hyp (s ^ (1 / (d : ℝ)))) := by
    have := hyp_pos h1 h2; positivity
  have h4 := Real.one_lt_exp_iff.2 h3
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

private lemma theta_iter_mem {d : ℕ} (hd : 1 ≤ d) (q : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < (theta d)^[q] s ∧ (theta d)^[q] s < 1 := by
  induction q with
  | zero => exact ⟨hs, hs1⟩
  | succ q ih => rw [Function.iterate_succ_apply']; exact theta_mem hd ih.1 ih.2

private lemma theta_small {d : ℕ} (hd : 1 ≤ d) (q : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ ∀ s, 0 < s → s ≤ s₀ → (theta d)^[q] s ≤ τ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  induction q generalizing τ with
  | zero =>
    exact ⟨min τ (1 / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num),
      fun s _ h => h.trans (min_le_left _ _)⟩
  | succ q ih =>
    have h1 : Tendsto (theta d) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (theta d) 0 := by
        unfold theta hyp
        have h3 : ContinuousAt (fun s : ℝ => s ^ (1 / (d : ℝ))) 0 :=
          Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
        have h4 : (0 : ℝ) ^ (1 / (d : ℝ)) = 0 := Real.zero_rpow (by positivity)
        have h5 : ContinuousAt (fun s : ℝ => Real.log ((1 + s ^ (1 / (d : ℝ))) /
            (1 - s ^ (1 / (d : ℝ))))) 0 := by
          refine ContinuousAt.log
            ((continuousAt_const.add h3).div (continuousAt_const.sub h3) ?_) ?_
          · simp only [h4]; norm_num
          · simp only [h4]; norm_num
        refine ((Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
          (continuousAt_const.mul h5))).sub continuousAt_const).div
          ((Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
          (continuousAt_const.mul h5))).add continuousAt_const) ?_
        positivity
      have h3 : theta d 0 = 0 := by
        unfold theta hyp
        rw [Real.zero_rpow (by positivity)]; simp
      have h4 := h2.tendsto
      rw [h3] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨s₁, hs₁, hs₁1, h⟩ := ih hτ
    obtain ⟨s₀, hs₀, hs₀'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h1.eventually (gt_mem_nhds hs₁))
    refine ⟨min s₀ (1 / 2), lt_min hs₀ (by norm_num), lt_of_le_of_lt (min_le_right _ _)
      (by norm_num), fun s hs hs' => ?_⟩
    rw [Function.iterate_succ_apply]
    have hs1 : s < 1 := lt_of_le_of_lt (hs'.trans (min_le_right _ _)) (by norm_num)
    exact h _ (theta_mem hd hs hs1).1 (le_of_lt (hs₀' ⟨hs, hs'.trans (min_le_left _ _)⟩))

/-- The pseudo-hyperbolic distance controls the difference of the hyperbolic radii. -/
private lemma hyp_diff {z e : ℂ} {t : ℝ} (hz : ‖z‖ < 1) (he : ‖e‖ < 1) (ht : 0 < t) (ht1 : t < 1)
    (h : ‖z - e‖ ≤ t * ‖1 - (starRingEnd ℂ) e * z‖) : |hyp ‖z‖ - hyp ‖e‖| ≤ hyp t := by
  have key : |‖z‖ - ‖e‖| ≤ t * (1 - ‖z‖ * ‖e‖) := by
    have h1 : 0 ≤ 1 - ‖z‖ * ‖e‖ := by nlinarith [norm_nonneg z, norm_nonneg e]
    rw [← abs_of_nonneg (mul_nonneg ht.le h1), ← sq_le_sq]
    have h2 : ‖z - e‖ ^ 2 ≤ t ^ 2 * ‖1 - (starRingEnd ℂ) e * z‖ ^ 2 := by
      rw [← mul_pow]; gcongr
    set X := z.re * e.re + z.im * e.im with hX
    have h3 : ‖z - e‖ ^ 2 = ‖z‖ ^ 2 + ‖e‖ ^ 2 - 2 * X := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hX]; ring
    have h4 : ‖1 - (starRingEnd ℂ) e * z‖ ^ 2 = 1 + ‖z‖ ^ 2 * ‖e‖ ^ 2 - 2 * X := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hX, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]; ring
    have h5 : X ≤ ‖z‖ * ‖e‖ := by
      refine abs_le_of_sq_le_sq' (a := X) ?_ (by positivity) |>.2
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply, hX]
      nlinarith [sq_nonneg (z.re * e.im - z.im * e.re)]
    rw [h3, h4] at h2
    have h6 : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h5)]
  obtain ⟨h1, h2⟩ := abs_le.1 key
  have hz0 := norm_nonneg z
  have he0 := norm_nonneg e
  have gen : ∀ p q : ℝ, 0 ≤ p → p < 1 → 0 ≤ q → q < 1 → p - q ≤ t * (1 - p * q) →
      hyp p - hyp q ≤ hyp t := by
    intro p q hp hp1 hq hq1 h
    have : hyp p ≤ hyp q + hyp t := by
      unfold hyp
      rw [← Real.log_mul (div_pos (by linarith) (by linarith)).ne'
        (div_pos (by linarith) (by linarith)).ne']
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
      nlinarith
    linarith
  rw [abs_le]
  constructor
  · have := gen ‖e‖ ‖z‖ he0 he hz0 hz (by rw [mul_comm ‖e‖]; linarith)
    linarith
  · exact gen ‖z‖ ‖e‖ hz0 hz he0 he h2

/-- Möbius invariance of the pseudo-hyperbolic distance. -/
private lemma ph_invariant {b z e : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) (he : ‖e‖ < 1) {t : ℝ}
    (h : ‖mob b z - mob b e‖ ≤ t * ‖1 - (starRingEnd ℂ) (mob b e) * mob b z‖) :
    ‖z - e‖ ≤ t * ‖1 - (starRingEnd ℂ) e * z‖ := by
  have hz0 := mob_den hb hz
  have he0 := mob_den hb he
  have he0' : 1 + b * (starRingEnd ℂ) e ≠ 0 := by
    intro h
    apply he0
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  have hbb : 1 - (starRingEnd ℂ) b * b ≠ 0 := by
    have := mob_den (a := -b) (z := b) (by rwa [norm_neg]) hb
    simpa [sub_eq_add_neg] using this
  have h1 : mob b z - mob b e = (z - e) * (1 - (starRingEnd ℂ) b * b) /
      ((1 + (starRingEnd ℂ) b * z) * (1 + (starRingEnd ℂ) b * e)) := by
    rw [mob, mob, div_sub_div _ _ hz0 he0]; congr 1; ring
  have h2 : 1 - (starRingEnd ℂ) (mob b e) * mob b z = (1 - (starRingEnd ℂ) e * z) *
      (1 - (starRingEnd ℂ) b * b) /
      ((1 + b * (starRingEnd ℂ) e) * (1 + (starRingEnd ℂ) b * z)) := by
    rw [mob, mob, map_div₀, map_add, map_add, map_mul, map_one, Complex.conj_conj, div_mul_div_comm,
      eq_div_iff (mul_ne_zero he0' hz0), sub_mul, div_mul_cancel₀ _ (mul_ne_zero he0' hz0)]
    ring
  have h3 : ‖1 + b * (starRingEnd ℂ) e‖ = ‖1 + (starRingEnd ℂ) b * e‖ := by
    rw [← RCLike.norm_conj]; simp
  have hpos : 0 < ‖1 - (starRingEnd ℂ) b * b‖ /
      (‖1 + (starRingEnd ℂ) b * z‖ * ‖1 + (starRingEnd ℂ) b * e‖) :=
    div_pos (norm_pos_iff.2 hbb) (mul_pos (norm_pos_iff.2 hz0) (norm_pos_iff.2 he0))
  rw [h1, h2, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, h3] at h
  refine le_of_mul_le_mul_right ?_ hpos
  calc _ = _ := by rw [mul_div_assoc]
    _ ≤ _ := h
    _ = _ := by rw [mul_comm ‖1 + (starRingEnd ℂ) b * e‖]; ring

/-- Control of connected sets through a branched step. -/
private lemma branched_control {d μ : ℕ} (hμ : 1 ≤ μ) (hμd : μ ≤ d) {b : ℂ} (hb : ‖b‖ < 1) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) {E : Set ℂ} (hE : IsPreconnected E) (hEb : ∀ z ∈ E, ‖z‖ < 1)
    (h0 : (0 : ℂ) ∈ E) (h : ∀ z ∈ E, ‖mob (-(b ^ μ)) (mob b z ^ μ)‖ ≤ s) :
    ∀ z ∈ E, ‖z‖ ≤ theta d s := by
  have hd : 1 ≤ d := hμ.trans hμd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hμ0 : μ ≠ 0 := by omega
  have hμ0' : (0 : ℝ) < μ := by exact_mod_cast hμ
  set t := s ^ (1 / (d : ℝ)) with ht
  obtain ⟨ht0, ht1⟩ := root_mem hd hs hs1
  rw [← ht] at ht0 ht1
  have htμ : s ≤ t ^ μ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by
        rw [one_div, inv_mul_le_iff₀ hd0, mul_one]; exact_mod_cast hμd)
  set Ω := Polynomial.nthRootsFinset μ (1 : ℂ) with hΩ
  have hprim := Complex.isPrimitiveRoot_exp μ hμ0
  have hcard : Ω.card = μ := hprim.card_nthRootsFinset
  have hωn : ∀ ω ∈ Ω, ‖ω‖ = 1 := fun ω hω => by
    have h1 := (Polynomial.mem_nthRootsFinset hμ 1).1 hω
    exact Complex.norm_eq_one_of_pow_eq_one h1 hμ0
  have hωb : ∀ ω ∈ Ω, ‖ω * b‖ < 1 := fun ω hω => by rw [norm_mul, hωn ω hω, one_mul]; exact hb
  have hbn : ‖-b‖ < 1 := by rwa [norm_neg]
  -- each point is close to one of the finitely many centres
  have hcov : ∀ z ∈ E, ∃ ω ∈ Ω, ‖mob b z - ω * b‖ ≤
      t * ‖1 - (starRingEnd ℂ) (ω * b) * mob b z‖ := by
    intro z hz
    set u := mob b z with hu
    have hu1 : ‖u‖ < 1 := mob_norm_lt hb (hEb z hz)
    have hbμ : ‖b ^ μ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb hμ0
    have huμ : ‖u ^ μ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu1 hμ0
    by_contra hcon
    push Not at hcon
    have h1 := h z hz
    have hden := mob_den (a := -(b ^ μ)) (by rwa [norm_neg]) huμ
    rw [mob, norm_div, div_le_iff₀ (norm_pos_iff.2 hden)] at h1
    have h2 : u ^ μ + -(b ^ μ) = ∏ ω ∈ Ω, (u - ω * b) := by
      rw [← sub_eq_add_neg]; exact hprim.pow_sub_pow_eq_prod_sub_mul u b hμ
    have h3 : 1 + (starRingEnd ℂ) (-(b ^ μ)) * u ^ μ =
        ∏ ω ∈ Ω, (1 - ω * ((starRingEnd ℂ) b * u)) := by
      rw [← hprim.pow_sub_pow_eq_prod_sub_mul 1 ((starRingEnd ℂ) b * u) hμ]
      simp [mul_pow, sub_eq_add_neg]
    have h4 : ∏ ω ∈ Ω, ‖1 - ω * ((starRingEnd ℂ) b * u)‖ =
        ∏ ω ∈ Ω, ‖1 - (starRingEnd ℂ) (ω * b) * u‖ := by
      refine Finset.prod_nbij' (fun ω => (starRingEnd ℂ) ω) (fun ω => (starRingEnd ℂ) ω)
        ?_ ?_ ?_ ?_ ?_
      · intro ω hω
        rw [Polynomial.mem_nthRootsFinset hμ] at hω ⊢
        rw [← map_pow, hω, map_one]
      · intro ω hω
        rw [Polynomial.mem_nthRootsFinset hμ] at hω ⊢
        rw [← map_pow, hω, map_one]
      · intro ω _; simp
      · intro ω _; simp
      · intro ω _; rw [map_mul, Complex.conj_conj, mul_assoc]
    rw [h2, h3, norm_prod, norm_prod, h4] at h1
    have hne : Ω.Nonempty := by rw [← Finset.card_pos, hcard]; omega
    have h5 : t ^ μ * ∏ ω ∈ Ω, ‖1 - (starRingEnd ℂ) (ω * b) * u‖ < ∏ ω ∈ Ω, ‖u - ω * b‖ := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun ω hω => ?_) hcon hne
      refine mul_pos ht0 (norm_pos_iff.2 ?_)
      have := mob_den (a := -(ω * b)) (z := u) (by rw [norm_neg]; exact hωb ω hω) hu1
      simpa [sub_eq_add_neg] using this
    have h6 : s * ∏ ω ∈ Ω, ‖1 - (starRingEnd ℂ) (ω * b) * u‖ ≤
        t ^ μ * ∏ ω ∈ Ω, ‖1 - (starRingEnd ℂ) (ω * b) * u‖ := by gcongr
    linarith
  set e : ℂ → ℂ := fun ω => mob (-b) (ω * b) with he
  have he1 : ∀ ω ∈ Ω, ‖e ω‖ < 1 := fun ω hω => mob_norm_lt hbn (hωb ω hω)
  have hbe : ∀ ω ∈ Ω, mob b (e ω) = ω * b := fun ω hω => mob_mob_neg hb (hωb ω hω)
  intro z hz
  have hvar := cover_var hE (u := fun z => hyp ‖z‖) (by
      intro w hw
      have hw1 := hEb w hw
      have hw0 := norm_nonneg w
      unfold hyp
      refine ContinuousAt.continuousWithinAt (ContinuousAt.log ?_ ?_)
      · exact (continuousAt_const.add continuous_norm.continuousAt).div
          (continuousAt_const.sub continuous_norm.continuousAt) (by linarith)
      · exact (div_pos (by linarith) (by linarith)).ne') Ω
    (fun ω => {z | ‖mob b z - ω * b‖ ≤ t * ‖1 - (starRingEnd ℂ) (ω * b) * mob b z‖}) hcov
    (L := 2 * hyp t) (by have := hyp_pos ht0 ht1; positivity)
    (by
      intro ω hω p hp hpω q hq hqω
      have h1 : ∀ p ∈ E, ‖mob b p - ω * b‖ ≤ t * ‖1 - (starRingEnd ℂ) (ω * b) * mob b p‖ →
          |hyp ‖p‖ - hyp ‖e ω‖| ≤ hyp t := fun p hp hpω =>
        hyp_diff (hEb p hp) (he1 ω hω) ht0 ht1
          (ph_invariant hb (hEb p hp) (he1 ω hω) (by rw [hbe ω hω]; exact hpω))
      have h2 := h1 p hp hpω
      have h3 := h1 q hq hqω
      rw [abs_sub_comm] at h3
      have := abs_sub_le (hyp ‖p‖) (hyp ‖e ω‖) (hyp ‖q‖)
      linarith) hz h0
  have h1 : hyp ‖z‖ ≤ d * (2 * hyp t) := by
    have h2 : hyp ‖(0 : ℂ)‖ = 0 := by simp [hyp]
    simp only [h2, sub_zero, hcard] at hvar
    refine (le_abs_self _).trans (hvar.trans ?_)
    have := hyp_pos ht0 ht1
    gcongr
  exact le_of_hyp_le (hEb z hz) (norm_nonneg _) h1

end

/-! ### Distortion of charts -/

section

variable {φ : ℂ → ℂ} {V : Set ℂ} {x : ℂ}

/-- The derivative of a chart is controlled by the distance to the complement of its image. -/
private lemma chart_deriv_le (h : IsChart φ V x) (hV : Vᶜ.Nonempty) {a : ℂ} (ha : ‖a‖ < 1) :
    ‖deriv φ a‖ * (1 - ‖a‖) ≤ 4 * infDist (φ a) Vᶜ := by
  set R := 1 - ‖a‖ with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  have hsub : ∀ z ∈ ball (0 : ℂ) 1, a + (R : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖a + (R : ℂ) * z‖ ≤ ‖a‖ + R * ‖z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
      _ < ‖a‖ + R * 1 := by gcongr
      _ = 1 := by rw [hR]; ring
  have ha' : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hd0 : deriv φ a ≠ 0 := Complex.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj ha'
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  set g : ℂ → ℂ := fun z => (φ (a + (R : ℂ) * z) - φ a) / ((R : ℂ) * deriv φ a) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    ((h.diff.comp (by fun_prop) hsub).sub_const _).div_const _
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw hzw
    simp only [hg] at hzw
    rw [div_left_inj₀ (mul_ne_zero hRc hd0), sub_left_inj] at hzw
    have h1 := h.inj (hsub z hz) (hsub w hw) hzw
    exact mul_left_cancel₀ hRc (add_left_cancel h1)
  have hg0 : g 0 = 0 := by simp [hg]
  have hg1 : deriv g 0 = 1 := by
    have h1 : HasDerivAt φ (deriv φ a) (a + (R : ℂ) * 0) := by
      rw [mul_zero, add_zero]
      exact (h.diff.differentiableAt (isOpen_ball.mem_nhds ha')).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => a + (R : ℂ) * z) R 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)).const_add a
    have h3 := ((h1.comp (0 : ℂ) h2).sub_const (φ a)).div_const ((R : ℂ) * deriv φ a)
    have h4 : HasDerivAt g (deriv φ a * R / ((R : ℂ) * deriv φ a)) 0 := h3
    rw [h4.deriv, mul_comm, div_self (mul_ne_zero hRc hd0)]
  have hq := MathlibExt.Analysis.Complex.KoebeQuarterWanted.koebe_quarter g hgd hgi hg0 hg1
  have hc : 0 < R * ‖deriv φ a‖ := mul_pos hR0 (norm_pos_iff.2 hd0)
  have hball : ball (φ a) (R * ‖deriv φ a‖ / 4) ⊆ V := by
    intro w hw
    have h1 : (w - φ a) / ((R : ℂ) * deriv φ a) ∈ ball (0 : ℂ) (1 / 4) := by
      rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR0, div_lt_iff₀ hc, ← dist_eq_norm]
      rw [mem_ball] at hw; linarith
    obtain ⟨z, hz, hzw⟩ := hq h1
    simp only [hg] at hzw
    rw [div_left_inj₀ (mul_ne_zero hRc hd0), sub_left_inj] at hzw
    rw [← hzw]
    exact h.maps (mem_ball_zero_iff.1 (hsub z hz))
  have h1 : R * ‖deriv φ a‖ / 4 ≤ infDist (φ a) Vᶜ := by
    refine (le_infDist hV).2 fun w hw => ?_
    by_contra h2
    exact hw (hball (by rw [mem_ball, dist_comm]; exact not_le.1 h2))
  linarith

/-- Local distortion of a chart. -/
private lemma chart_local (h : IsChart φ V x) (hV : Vᶜ.Nonempty) {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : dist z a ≤ (1 - ‖a‖) / 16) :
    dist (φ z) (φ a) * (1 - ‖a‖) ≤ 6 * infDist (φ a) Vᶜ * dist z a := by
  set ρ := (1 - ‖a‖) / 16 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hin : ∀ w ∈ closedBall a ρ, 15 * ρ ≤ 1 - ‖w‖ := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have := norm_sub_norm_le w a
    linarith
  have hsub : closedBall a ρ ⊆ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff]; linarith [hin w hw]
  have hcont : ContinuousOn (fun w => infDist (φ w) Vᶜ) (closedBall a ρ) :=
    (continuous_infDist_pt _).comp_continuousOn (h.diff.continuousOn.mono hsub)
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall a ρ).exists_isMaxOn
    ⟨a, mem_closedBall_self hρ0.le⟩ hcont
  set M := infDist (φ w₀) Vᶜ with hM
  have hM0 : 0 ≤ M := infDist_nonneg
  have hder : ∀ w ∈ closedBall a ρ, ‖deriv φ w‖ ≤ 4 * M / (15 * ρ) := fun w hw => by
    have h1 := chart_deriv_le h hV (mem_ball_zero_iff.1 (hsub hw))
    have h2 : infDist (φ w) Vᶜ ≤ M := hmax hw
    rw [le_div_iff₀ (by positivity)]
    calc ‖deriv φ w‖ * (15 * ρ) ≤ ‖deriv φ w‖ * (1 - ‖w‖) := by gcongr; exact hin w hw
      _ ≤ _ := h1.trans (by linarith)
  have hmv : ∀ w ∈ closedBall a ρ, dist (φ w) (φ a) ≤ 4 * M / (15 * ρ) * dist w a := by
    intro w hw
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall a ρ).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => h.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hu))) hder
      (mem_closedBall_self hρ0.le) hw
  have h1 := hmv w₀ hw₀
  have h2 : M ≤ infDist (φ a) Vᶜ + dist (φ w₀) (φ a) := infDist_le_infDist_add_dist
  have h3 : 4 * M / (15 * ρ) * dist w₀ a ≤ 4 * M / 15 := by
    calc _ ≤ 4 * M / (15 * ρ) * ρ := by gcongr; exact hw₀
      _ = _ := by field_simp
  have h4 : M ≤ 15 / 11 * infDist (φ a) Vᶜ := by linarith
  have h5 := hmv z hz
  have h6 : 1 - ‖a‖ = 16 * ρ := by rw [hρ]; ring
  rw [h6]
  calc dist (φ z) (φ a) * (16 * ρ) ≤ 4 * M / (15 * ρ) * dist z a * (16 * ρ) := by gcongr
    _ = 64 / 15 * M * dist z a := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

/-- Distortion of a chart on a smaller disc. -/
private lemma chart_distortion {τ : ℝ} (hτ1 : τ < 1) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (φ : ℂ → ℂ) (V : Set ℂ) (x : ℂ), IsChart φ V x → Vᶜ.Nonempty → ∀ a b : ℂ, ‖a‖ ≤ τ → ‖b‖ ≤ τ →
      dist (φ b) (φ a) ≤ C * infDist (φ a) Vᶜ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (32 / (1 - τ))
  have hτ0 : 0 < 1 - τ := by linarith
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  refine ⟨2 ^ N, one_le_pow₀ (by norm_num), fun φ V x h hV a b ha hb => ?_⟩
  set p : ℕ → ℂ := fun i => a + ((i / N : ℝ) : ℂ) * (b - a) with hp
  have hpτ : ∀ i ≤ N, ‖p i‖ ≤ τ := by
    intro i hi
    have h1 : p i ∈ closedBall (0 : ℂ) τ := by
      have h2 := (convex_closedBall (0 : ℂ) τ).add_smul_sub_mem (mem_closedBall_zero_iff.2 ha)
        (mem_closedBall_zero_iff.2 hb) (t := (i / N : ℝ))
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) hN0.le⟩
      simpa [hp, Complex.real_smul] using h2
    exact mem_closedBall_zero_iff.1 h1
  have hstep : ∀ i, dist (p (i + 1)) (p i) ≤ (1 - τ) / 16 := by
    intro i
    have h1 : p (i + 1) - p i = ((1 / N : ℝ) : ℂ) * (b - a) := by
      simp only [hp]; push_cast; ring
    rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : ‖b - a‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    calc 1 / (N : ℝ) * ‖b - a‖ ≤ 1 / N * 2 := by gcongr
      _ ≤ (1 - τ) / 16 := by
        rw [div_lt_iff₀ hτ0] at hN
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hN0 (by norm_num)]; linarith
  set δ := infDist (φ a) Vᶜ with hδ
  have hδ0 : 0 ≤ δ := infDist_nonneg
  have key : ∀ i ≤ N, dist (φ (p i)) (φ a) ≤ (2 ^ i - 1) * δ := by
    intro i
    induction i with
    | zero => intro _; simp [hp]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hpτ i (by omega)
      have h3 := chart_local h hV (a := p i) (z := p (i + 1)) (by linarith)
        ((hstep i).trans (by linarith))
      have h4 : infDist (φ (p i)) Vᶜ ≤ 2 ^ i * δ := by
        have := infDist_le_infDist_add_dist (s := Vᶜ) (x := φ (p i)) (y := φ a)
        linarith
      have h5 : dist (φ (p (i + 1))) (φ (p i)) ≤ 2 ^ i * δ := by
        have h6 : 0 < 1 - ‖p i‖ := by linarith
        have h7 : dist (p (i + 1)) (p i) ≤ (1 - ‖p i‖) / 16 := (hstep i).trans (by linarith)
        refine le_of_mul_le_mul_right (h3.trans ?_) h6
        have h8 : (0 : ℝ) ≤ 2 ^ i * δ := by positivity
        have h9 : 0 ≤ infDist (φ (p i)) Vᶜ := infDist_nonneg
        calc 6 * infDist (φ (p i)) Vᶜ * dist (p (i + 1)) (p i)
            ≤ 6 * (2 ^ i * δ) * ((1 - ‖p i‖) / 16) := by gcongr
          _ ≤ _ := by nlinarith
      have h6 := dist_triangle (φ (p (i + 1))) (φ (p i)) (φ a)
      rw [pow_succ]; linarith
  have h1 := key N le_rfl
  have h2 : p N = b := by simp only [hp]; rw [div_self hN0.ne']; push_cast; ring
  rw [h2] at h1
  linarith

/-- The inverse of a chart as a continuous map. -/
private lemma chart_inverse (h : IsChart φ V x) : ∃ g : ℂ → ℂ, ContinuousOn g V ∧
    (∀ w ∈ V, ‖g w‖ < 1 ∧ φ (g w) = w) ∧ ∀ z, ‖z‖ < 1 → g (φ z) = z := by
  classical
  choose! g hg1 hg2 using fun w (hw : w ∈ V) => h.exists_of_mem hw
  have hgφ : ∀ z, ‖z‖ < 1 → g (φ z) = z := fun z hz =>
    h.inj (mem_ball_zero_iff.2 (hg1 _ (h.maps hz))) (mem_ball_zero_iff.2 hz) (hg2 _ (h.maps hz))
  refine ⟨g, fun w hw => ?_, fun w hw => ⟨hg1 w hw, hg2 w hw⟩, hgφ⟩
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.1 hu
  obtain ⟨N, hN⟩ := h2.exists_forall_of_atTop
  rw [← tendsto_add_atTop_iff_nat N]
  refine h.tendsto_inv (fun k => hg1 _ (hN _ (Nat.le_add_left N k))) (hg1 w hw) ?_
  rw [hg2 w hw]
  refine ((tendsto_add_atTop_iff_nat N).2 h1).congr fun k => ?_
  exact (hg2 _ (hN _ (Nat.le_add_left N k))).symm

end

/-! ### Counting critical points along a pullback -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

open scoped Classical in
/-- The number of times the pullbacks of a disc along an orbit meet the critical set. -/
private noncomputable def hits (P : Polynomial ℂ) (r : ℝ) : ℕ → ℂ → ℕ
  | 0, _ => 0
  | m + 1, x => hits P r m (ev P x) +
      if ∃ c ∈ W P (m + 1) x r, P.derivative.eval c = 0 then 1 else 0

/-- Each pullback of the disc along the orbit contains at most one critical point. -/
private def Sep (P : Polynomial ℂ) (r : ℝ) (m : ℕ) (x : ℂ) : Prop :=
  ∀ l i, l + i = m → 1 ≤ l → ∀ w ∈ W P l ((ev P)^[i] x) r, ∀ w' ∈ W P l ((ev P)^[i] x) r,
    P.derivative.eval w = 0 → P.derivative.eval w' = 0 → w = w'

private lemma Sep.tail {r : ℝ} {m : ℕ} {x : ℂ} (h : Sep P r (m + 1) x) : Sep P r m (ev P x) := by
  intro l i hli hl w hw w' hw'
  rw [← Function.iterate_succ_apply] at hw hw'
  exact h l (i + 1) (by omega) hl w hw w' hw'

private lemma chart_disc (x : ℂ) {r : ℝ} (hr : 0 < r) :
    IsChart (fun z => x + (r : ℂ) * z) (W P 0 x r) x where
  diff := by fun_prop
  inj := by
    intro z _ w _ h
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) (add_left_cancel h)
  image := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [W_zero x hr]
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_ball, dist_rs_arg x hr.le]
      rw [mem_ball_zero_iff] at hz; nlinarith
    · intro hw
      refine ⟨(w - x) / r, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          div_lt_one hr, ← dist_eq_norm]; exact hw
      · simp only; rw [mul_div_cancel₀ _ hr', add_sub_cancel]
  zero := by simp

/-- Charts of pullbacks of discs, with control of connected sets through the branch points. -/
private lemma chart_ctl (hP : 2 ≤ P.natDegree) {r : ℝ} (hr : 0 < r) (m : ℕ) : ∀ x : ℂ, Sep P r m x →
    ∃ φ, IsChart φ (W P m x r) x ∧ ∀ s, 0 < s → s < 1 → ∀ E : Set ℂ, IsPreconnected E →
      (∀ z ∈ E, ‖z‖ < 1) → (0 : ℂ) ∈ E →
      (∀ z ∈ E, dist ((ev P)^[m] (φ z)) ((ev P)^[m] x) ≤ s * r) →
      ∀ z ∈ E, ‖z‖ ≤ (theta P.natDegree)^[hits P r m x] s := by
  induction m with
  | zero =>
    intro x _
    refine ⟨_, chart_disc x hr, fun s hs hs1 E _ _ _ h z hz => ?_⟩
    have h1 := h z hz
    simp only [Function.iterate_zero, id, hits] at h1 ⊢
    rw [dist_rs_arg x hr.le, mul_comm] at h1
    exact le_of_mul_le_mul_right h1 hr
  | succ m ih =>
    intro x hsep
    obtain ⟨φ, hφ, hctl⟩ := ih (ev P x) hsep.tail
    have hU := isOpen_W (P := P) m (ev P x) r
    by_cases hc : ∃ c ∈ W P (m + 1) x r, P.derivative.eval c = 0
    · obtain ⟨c, hcW, hc0⟩ := hc
      have honly : ∀ w ∈ W P (m + 1) x r, P.derivative.eval w = 0 → w = c := fun w hw hw0 =>
        hsep (m + 1) 0 (by omega) (by omega) w hw c hcW hw0 hc0
      have hh : hits P r (m + 1) x = hits P r m (ev P x) + 1 := by
        rw [hits, ite_eq_left ⟨c, hcW, hc0⟩]
      rw [W_succ m x hr] at hcW honly ⊢
      obtain ⟨μ, hμ1, hμd, b, hb, ψ, hψ, hψf⟩ := chart_branched hP hU hφ hcW honly
      have hμ0 : μ ≠ 0 := by omega
      have hbμ : ‖-(b ^ μ)‖ < 1 := by
        rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb hμ0
      refine ⟨ψ, hψ, fun s hs hs1 E hE hE1 hE0 h => ?_⟩
      set Q : ℂ → ℂ := fun z => mob (-(b ^ μ)) (mob b z ^ μ) with hQ
      have hbp : ∀ z, ‖z‖ < 1 → ‖mob b z ^ μ‖ < 1 := fun z hz => by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mob_norm_lt hb hz) hμ0
      have hQ1 : ∀ z, ‖z‖ < 1 → ‖Q z‖ < 1 := fun z hz => mob_norm_lt hbμ (hbp z hz)
      have hQc : ContinuousOn Q (ball 0 1) :=
        (mob_diff hbμ).continuousOn.comp ((mob_diff hb).continuousOn.pow μ) fun z hz =>
          mem_ball_zero_iff.2 (hbp z (mem_ball_zero_iff.1 hz))
      have hQ0 : Q 0 = 0 := by
        simp only [hQ]; rw [mob_zero, mob, add_neg_cancel, zero_div]
      obtain ⟨t1, t2⟩ := theta_iter_mem (by omega : 1 ≤ P.natDegree) (hits P r m (ev P x)) hs hs1
      have h1 : ∀ z ∈ E, ‖Q z‖ ≤ (theta P.natDegree)^[hits P r m (ev P x)] s := by
        intro z hz
        refine hctl s hs hs1 (Q '' E) (hE.image Q (hQc.mono fun w hw =>
          mem_ball_zero_iff.2 (hE1 w hw))) ?_ ⟨0, hE0, hQ0⟩ ?_ _ (mem_image_of_mem Q hz)
        · rintro _ ⟨w, hw, rfl⟩; exact hQ1 w (hE1 w hw)
        · rintro _ ⟨w, hw, rfl⟩
          rw [← hψf w (hE1 w hw)]
          exact h w hw
      rw [hh, Function.iterate_succ_apply']
      exact branched_control hμ1 hμd hb t1 t2 hE hE1 hE0 h1
    · have hh : hits P r (m + 1) x = hits P r m (ev P x) := by
        rw [hits, ite_eq_right hc, add_zero]
      push Not at hc
      rw [W_succ m x hr] at hc ⊢
      obtain ⟨ψ, hψ, hψf⟩ := chart_unbranched hP hU hφ hc
      refine ⟨ψ, hψ, fun s hs hs1 E hE hE1 hE0 h => ?_⟩
      rw [hh]
      refine hctl s hs hs1 E hE hE1 hE0 fun z hz => ?_
      rw [← hψf z (hE1 z hz)]
      exact h z hz

/-- Charts of pullbacks that never meet the critical set. -/
private lemma chart_affine (hP : 2 ≤ P.natDegree) {r : ℝ} (hr : 0 < r) (m : ℕ) : ∀ x : ℂ,
    (∀ l i, l + i = m → 1 ≤ l → ∀ w ∈ W P l ((ev P)^[i] x) r, P.derivative.eval w ≠ 0) →
    ∃ φ, IsChart φ (W P m x r) x ∧
      ∀ z, ‖z‖ < 1 → (ev P)^[m] (φ z) = (ev P)^[m] x + (r : ℂ) * z := by
  induction m with
  | zero => exact fun x _ => ⟨_, chart_disc x hr, fun z _ => rfl⟩
  | succ m ih =>
    intro x h
    obtain ⟨φ, hφ, hφf⟩ := ih (ev P x) fun l i hli hl w hw => by
      rw [← Function.iterate_succ_apply] at hw
      exact h l (i + 1) (by omega) hl w hw
    have hc := h (m + 1) 0 (by omega) (by omega)
    simp only [Function.iterate_zero, id] at hc
    rw [W_succ m x hr] at hc ⊢
    obtain ⟨ψ, hψ, hψf⟩ := chart_unbranched hP (isOpen_W _ _ _) hφ hc
    refine ⟨ψ, hψ, fun z hz => ?_⟩
    rw [Function.iterate_succ_apply, hψf z hz, hφf z hz]; rfl

/-- The fibres of an iterate in a pullback have bounded cardinality. -/
private lemma fibre_card (hP : 2 ≤ P.natDegree) {r : ℝ} (hr : 0 < r) (p : ℂ) (m : ℕ) : ∀ x : ℂ,
    Sep P r m x → ∃ T : Finset ℂ, T.card ≤ P.natDegree ^ hits P r m x ∧
      ∀ w ∈ W P m x r, (ev P)^[m] w = p → w ∈ T := by
  classical
  induction m with
  | zero => exact fun x _ => ⟨{p}, by simp [hits], fun w _ h => by simpa using h⟩
  | succ m ih =>
    intro x hsep
    obtain ⟨T, hT, hT'⟩ := ih (ev P x) hsep.tail
    have hmaps : ∀ w ∈ W P (m + 1) x r, ev P w ∈ W P m (ev P x) r := fun w hw => by
      rw [← W_image hP m x hr]; exact mem_image_of_mem _ hw
    by_cases hc : ∃ c ∈ W P (m + 1) x r, P.derivative.eval c = 0
    · have hh : hits P r (m + 1) x = hits P r m (ev P x) + 1 := by rw [hits, ite_eq_left hc]
      refine ⟨T.biUnion fun t => (P - Polynomial.C t).roots.toFinset, ?_, fun w hw h => ?_⟩
      · rw [hh, pow_succ]
        refine (Finset.card_biUnion_le_card_mul T _ P.natDegree fun t _ => ?_).trans
          (Nat.mul_le_mul_right _ hT)
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        rw [Polynomial.natDegree_sub_C]
      · refine Finset.mem_biUnion.2 ⟨ev P w, hT' _ (hmaps w hw) h, ?_⟩
        have hne : P - Polynomial.C (ev P w) ≠ 0 := by
          intro h
          have : P = Polynomial.C (ev P w) := sub_eq_zero.1 h
          rw [this, Polynomial.natDegree_C] at hP; omega
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        simp [ev]
    · have hh : hits P r (m + 1) x = hits P r m (ev P x) := by rw [hits, ite_eq_right hc, add_zero]
      push Not at hc
      obtain ⟨φ, hφ, -⟩ := chart_ctl hP hr m (ev P x) hsep.tail
      have hinj : InjOn (ev P) (W P (m + 1) x r) := by
        rw [W_succ m x hr] at hc ⊢
        obtain ⟨ψ, hψ, hψf⟩ := chart_unbranched hP (isOpen_W _ _ _) hφ hc
        intro w hw w' hw' heq
        obtain ⟨z, hz, rfl⟩ := hψ.exists_of_mem hw
        obtain ⟨z', hz', rfl⟩ := hψ.exists_of_mem hw'
        rw [hψf z hz, hψf z' hz'] at heq
        rw [hφ.inj (mem_ball_zero_iff.2 hz) (mem_ball_zero_iff.2 hz') heq]
      set g : ℂ → ℂ := fun t => if h : ∃ w ∈ W P (m + 1) x r, ev P w = t then h.choose else 0
        with hg
      refine ⟨T.image g, by rw [hh]; exact Finset.card_image_le.trans hT, fun w hw h => ?_⟩
      refine Finset.mem_image.2 ⟨ev P w, hT' _ (hmaps w hw) h, ?_⟩
      have hex : ∃ w' ∈ W P (m + 1) x r, ev P w' = ev P w := ⟨w, hw, rfl⟩
      simp only [hg]
      rw [dite_eq_left hex]
      exact hinj hex.choose_spec.1 hw hex.choose_spec.2

private lemma W_compl_nonempty (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (m : ℕ) (x : ℂ) (r : ℝ) :
    (W P m x r)ᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := W_bounded hP hG m x r
  refine ⟨((|R| + 1 : ℝ) : ℂ), fun h => ?_⟩
  have := hR _ h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
  linarith [le_abs_self R]

private lemma theta_iter_bound {d : ℕ} (hd : 1 ≤ d) (q : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ h ≤ q, (theta d)^[h] s ≤ τ := by
  induction q with
  | zero => exact ⟨s, hs, hs1, fun h hh => by rw [Nat.le_zero.1 hh]; rfl⟩
  | succ q ih =>
    obtain ⟨τ, h1, h2, h3⟩ := ih
    obtain ⟨h4, h5⟩ := theta_iter_mem hd (q + 1) hs hs1
    refine ⟨max τ ((theta d)^[q + 1] s), lt_max_of_lt_left h1, max_lt h2 h5, fun h hh => ?_⟩
    rcases Nat.le_succ_iff.1 hh with hh | rfl
    · exact (h3 h hh).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Points of a pullback of a smaller concentric disc in the chart. -/
private lemma core_chart (hP : 2 ≤ P.natDegree) {r : ℝ} (hr : 0 < r) {m : ℕ} {x : ℂ}
    (hsep : Sep P r m x) : ∃ φ, IsChart φ (W P m x r) x ∧ ∀ s, 0 < s → s < 1 →
      ∀ w ∈ W P m x (s * r), ∃ z, ‖z‖ ≤ (theta P.natDegree)^[hits P r m x] s ∧ ‖z‖ < 1 ∧
        φ z = w := by
  obtain ⟨φ, hφ, hctl⟩ := chart_ctl hP hr m x hsep
  obtain ⟨g, hgc, hg, hgφ⟩ := chart_inverse hφ
  refine ⟨φ, hφ, fun s hs hs1 w hw => ?_⟩
  have hsr : 0 < s * r := mul_pos hs hr
  have hsub : W P m x (s * r) ⊆ W P m x r := W_mono hsr (by nlinarith)
  refine ⟨g w, ?_, (hg w (hsub hw)).1, (hg w (hsub hw)).2⟩
  refine hctl s hs hs1 (g '' W P m x (s * r)) ((isPreconnected_W _ _ _).image g (hgc.mono hsub))
    ?_ ⟨x, mem_W _ _ hsr, ?_⟩ ?_ _ (mem_image_of_mem g hw)
  · rintro _ ⟨u, hu, rfl⟩; exact (hg u (hsub hu)).1
  · have := hgφ 0 (by simp)
    rwa [hφ.zero] at this
  · rintro _ ⟨u, hu, rfl⟩
    rw [(hg u (hsub hu)).2]; exact (W_maps hu).le

/-- Every point in the pullback of a smaller concentric disc lies at distance bounded above by a
constant times the inradius. -/
private lemma core_bound (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (q : ℕ) {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ r, 0 < r → ∀ m x, Sep P r m x → hits P r m x ≤ q →
      ∀ w ∈ W P m x (s * r), dist w x ≤ C * infDist x (W P m x r)ᶜ := by
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := theta_iter_bound (d := P.natDegree) (by omega) q hs hs1
  obtain ⟨C, hC1, hC⟩ := chart_distortion hτ1
  refine ⟨C, hC1, fun r hr m x hsep hh w hw => ?_⟩
  obtain ⟨φ, hφ, h⟩ := core_chart hP hr hsep
  obtain ⟨z, hz, -, rfl⟩ := h s hs hs1 w hw
  have := hC φ _ x hφ (W_compl_nonempty hP hG m x r) 0 z (by simpa using hτ0.le)
    (hz.trans (hτ _ hh))
  rwa [hφ.zero] at this

/-- The pullback of a very small concentric disc is much smaller than the inradius. -/
private lemma core_small (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (q : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ r, 0 < r → ∀ m x, Sep P r m x → hits P r m x ≤ q →
      ∀ w ∈ W P m x (s * r), dist w x ≤ κ * infDist x (W P m x r)ᶜ := by
  have hex : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ h ≤ q, (theta P.natDegree)^[h] s ≤
      min (1 / 16) (κ / 6) := by
    have key : ∀ q : ℕ, ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ ∀ s, 0 < s → s ≤ s₀ → ∀ h ≤ q,
        (theta P.natDegree)^[h] s ≤ min (1 / 16) (κ / 6) := by
      intro q
      induction q with
      | zero =>
        obtain ⟨s₀, h1, h2, h3⟩ := theta_small (d := P.natDegree) (by omega) 0
          (show 0 < min (1 / 16) (κ / 6) by positivity)
        exact ⟨s₀, h1, h2, fun s hs hs' h hh => by rw [Nat.le_zero.1 hh]; exact h3 s hs hs'⟩
      | succ q ih =>
        obtain ⟨s₁, h1, h2, h3⟩ := ih
        obtain ⟨s₂, h4, h5, h6⟩ := theta_small (d := P.natDegree) (by omega) (q + 1)
          (show 0 < min (1 / 16) (κ / 6) by positivity)
        refine ⟨min s₁ s₂, lt_min h1 h4, lt_of_le_of_lt (min_le_left _ _) h2,
          fun s hs hs' h hh => ?_⟩
        rcases Nat.le_succ_iff.1 hh with hh | rfl
        · exact h3 s hs (hs'.trans (min_le_left _ _)) h hh
        · exact h6 s hs (hs'.trans (min_le_right _ _))
    obtain ⟨s₀, h1, h2, h3⟩ := key q
    exact ⟨s₀, h1, h2, h3 s₀ h1 le_rfl⟩
  obtain ⟨s, hs, hs1, h⟩ := hex
  refine ⟨s, hs, hs1, fun r hr m x hsep hh w hw => ?_⟩
  obtain ⟨φ, hφ, h'⟩ := core_chart hP hr hsep
  obtain ⟨z, hz, -, rfl⟩ := h' s hs hs1 w hw
  have hz' := hz.trans (h _ hh)
  have h1 := chart_local hφ (W_compl_nonempty hP hG m x r) (a := 0) (z := z) (by simp) (by
    rw [norm_zero, dist_zero_right, sub_zero]; exact hz'.trans (min_le_left _ _))
  rw [norm_zero, sub_zero, mul_one, dist_zero_right, hφ.zero] at h1
  have h2 : ‖z‖ ≤ κ / 6 := hz'.trans (min_le_right _ _)
  have h3 : 0 ≤ infDist x (W P m x r)ᶜ := infDist_nonneg
  calc _ ≤ _ := h1
    _ ≤ 6 * infDist x (W P m x r)ᶜ * (κ / 6) := by gcongr
    _ = _ := by ring

end

/-! ### Smallness of pullbacks -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

private lemma evn_fiber_finite (hP : 2 ≤ P.natDegree) (m : ℕ) (u : ℂ) :
    ((ev P)^[m] ⁻¹' {u}).Finite := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ, preimage_comp]
    exact ih.preimage' fun b _ => ev_fiber_finite hP b

/-- Connected sets with small image under a fixed iterate are small. -/
private lemma small_comp (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ juliaSet P, ∀ E : Set ℂ, IsPreconnected E → x ∈ E →
      (∀ w ∈ E, dist ((ev P)^[m] w) ((ev P)^[m] x) ≤ r) → ∀ w ∈ E, dist w x < ε := by
  by_contra hcon
  push Not at hcon
  choose x hx E hE hxE hEr w hw hwε using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_julia hG).tendsto_subseq hx
  -- a radius whose circle misses the fibre
  obtain ⟨e, he, hee⟩ : ∃ e ∈ Ioo 0 ε,
      e ∉ (fun w => dist w a) '' ((ev P)^[m] ⁻¹' {(ev P)^[m] a}) := by
    by_contra h
    push Not at h
    exact (Ioo_infinite hε) (((evn_fiber_finite hP m _).image _).subset fun e he => h e he)
  choose u hu hue using fun j => (hE (φ j)).intermediate_value (hxE (φ j)) (hw (φ j))
    (f := fun w => dist w (x (φ j))) (by fun_prop)
    (show e ∈ Icc _ _ from ⟨by rw [dist_self]; exact he.1.le, he.2.le.trans (hwε (φ j))⟩)
  have hbd : ∀ᶠ j in atTop, u j ∈ closedBall a (e + 1) := by
    filter_upwards [hlim.eventually (ball_mem_nhds a one_pos)] with j hj
    rw [mem_closedBall]
    have h1 := dist_triangle (u j) (x (φ j)) a
    have h2 := hue j
    simp only [Function.comp] at hj h2
    linarith [mem_ball.1 hj]
  obtain ⟨N, hN⟩ := hbd.exists_forall_of_atTop
  obtain ⟨b, -, ψ, hψ, hub⟩ := (isCompact_closedBall a (e + 1)).tendsto_subseq
    (x := fun j => u (N + j)) (fun j => hN _ (Nat.le_add_right _ _))
  have hψ' : Tendsto (fun j => φ (N + ψ j)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_atTop_mono (fun j => Nat.le_add_left _ _) hψ.tendsto_atTop)
  have hxa : Tendsto (fun j => x (φ (N + ψ j))) atTop (𝓝 a) :=
    hlim.comp (tendsto_atTop_mono (fun j => Nat.le_add_left _ _) hψ.tendsto_atTop)
  apply hee
  refine ⟨b, ?_, ?_⟩
  · have h1 : Tendsto (fun j => dist ((ev P)^[m] (u (N + ψ j))) ((ev P)^[m] (x (φ (N + ψ j)))))
        atTop (𝓝 (dist ((ev P)^[m] b) ((ev P)^[m] a))) :=
      (((evn_continuous P m).tendsto b).comp hub).dist (((evn_continuous P m).tendsto a).comp hxa)
    have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hψ'
    exact dist_le_zero.1 (le_of_tendsto_of_tendsto' h1 h2 fun j => hEr _ _ (hu _))
  · have h1 : Tendsto (fun j => dist (u (N + ψ j)) (x (φ (N + ψ j)))) atTop (𝓝 (dist b a)) :=
      hub.dist hxa
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun j => ?_)
    exact (hue (N + ψ j)).symm

/-- The inradii of deep pullbacks at Julia points are small. -/
private lemma inradius_small (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ x ∈ juliaSet P, ∀ r ≤ 1, infDist x (W P m x r)ᶜ ≤ η := by
  by_contra hcon
  push Not at hcon
  choose m hm x hx r hr hlt using hcon
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_julia hG).tendsto_subseq hx
  obtain ⟨z, hz, hzA⟩ := exists_basin_near hG ha (half_pos hη)
  obtain ⟨R, hR⟩ := (isCompact_julia hG).isBounded.exists_norm_le
  have h1 : Tendsto (fun j => ‖(ev P)^[m (φ j)] z‖) atTop atTop :=
    (mem_basin.1 hzA).comp (tendsto_atTop_mono (fun j => hm (φ j)) hφ.tendsto_atTop)
  obtain ⟨j, hj1, hj2⟩ := ((h1.eventually_gt_atTop (R + 1)).and
    (hlim.eventually (ball_mem_nhds a (half_pos hη)))).exists
  have h2 : z ∈ W P (m (φ j)) (x (φ j)) (r (φ j)) := by
    by_contra h
    have h3 := infDist_le_dist_of_mem (x := x (φ j)) (s := (W P (m (φ j)) (x (φ j)) (r (φ j)))ᶜ) h
    have h4 := dist_triangle_left (x (φ j)) z a
    simp only [Function.comp] at hj2
    rw [dist_comm a (x (φ j)), dist_comm a z] at h4
    linarith [mem_ball.1 hz, mem_ball.1 hj2, hlt (φ j)]
  have h3 := W_maps h2
  have h4 := hR _ ((julia_evn_iff hP hG (m (φ j)) (x (φ j))).2 (hx (φ j)))
  rw [dist_eq_norm] at h3
  have h5 := norm_sub_norm_le ((ev P)^[m (φ j)] z) ((ev P)^[m (φ j)] (x (φ j)))
  linarith [hr (φ j)]

/-- The critical orbits outside the Julia set stay at distance at least `2 r` from it up to
time `k`. -/
private def Away (P : Polynomial ℂ) (r : ℝ) (k : ℕ) : Prop :=
  ∀ c, P.derivative.eval c = 0 → c ∉ juliaSet P → ∀ l ≤ k,
    2 * r ≤ infDist ((ev P)^[l] c) (juliaSet P)

/-- Pieces of pullbacks that land close to a Julia point are close to a Julia point. -/
private lemma near_piece (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r, 0 < r → ∀ m, (∀ x ∈ juliaSet P, Sep P r m x ∧ hits P r m x ≤ q) →
      ∀ η, (∀ x ∈ juliaSet P, infDist x (W P m x r)ᶜ ≤ η) →
      ∀ b, ∀ y ∈ juliaSet P, dist ((ev P)^[m] b) y < r / 2 →
      ∃ x ∈ juliaSet P, (ev P)^[m] x = y ∧
        ∀ E : Set ℂ, IsPreconnected E → b ∈ E → (∀ w ∈ E, dist ((ev P)^[m] w) y < r / 2) →
          ∀ w ∈ E, dist w x ≤ C * η := by
  obtain ⟨C, hC1, hC⟩ := core_bound hP hG q (s := 1 / 2) (by norm_num) (by norm_num)
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC1, fun r hr m hsep η hin b y hy hby => ?_⟩
  have h1 := image_cc (evn_continuous P m) (evn_isOpenMap hP m) (evn_isClosedMap P m)
    (isOpen_ball (x := y) (ε := r / 2)) (convex_ball _ _).isPreconnected (x := b) hby
  have h2 : y ∈ (ev P)^[m] '' connectedComponentIn ((ev P)^[m] ⁻¹' ball y (r / 2)) b := by
    rw [h1]; exact mem_ball_self (by positivity)
  obtain ⟨x, hx, hxy⟩ := h2
  have hxJ : x ∈ juliaSet P := (julia_evn_iff hP hG m x).1 (by rw [hxy]; exact hy)
  refine ⟨x, hxJ, hxy, fun E hE hbE hEr w hw => ?_⟩
  have h3 : w ∈ W P m x (1 / 2 * r) := by
    have h4 := hE.subset_connectedComponentIn hbE (F := (ev P)^[m] ⁻¹' ball y (r / 2)) hEr hw
    rw [connectedComponentIn_eq hx] at h4
    rw [W, hxy, show 1 / 2 * r = r / 2 by ring]; exact h4
  refine (hC r hr m x (hsep x hxJ).1 (hsep x hxJ).2 w h3).trans ?_
  gcongr; exact hin x hxJ

/-- Every small connected piece of a pullback is small compared with the inradii at Julia
points. -/
private lemma piece_small (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (q : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r, 0 < r → ∀ k m, m ≤ k → Away P r k →
      (∀ x ∈ juliaSet P, Sep P r m x ∧ hits P r m x ≤ q) → ∀ η, 0 ≤ η →
      (∀ x ∈ juliaSet P, infDist x (W P m x r)ᶜ ≤ η) →
      ∀ a, infDist ((ev P)^[m] a) (juliaSet P) < r → ∀ S : Set ℂ, IsPreconnected S → a ∈ S →
      (∀ w ∈ S, dist ((ev P)^[m] w) ((ev P)^[m] a) ≤ r / 8) → ∀ w ∈ S, dist w a ≤ K * η := by
  obtain ⟨C, hC1, hC⟩ := near_piece hP hG q
  obtain ⟨D, hD1, hD⟩ := chart_distortion (τ := 3 / 4) (by norm_num)
  refine ⟨max (2 * C) (D * ((1 + D) * C)), le_max_of_le_left (by linarith),
    fun r hr k m hmk haway hsep η hη hin a ha S hS haS hSr => ?_⟩
  have hC0 : 0 ≤ C := by linarith
  have hD0 : 0 ≤ D := by linarith
  have near := hC r hr m hsep η hin
  set p := (ev P)^[m] a with hp
  obtain ⟨y, hy, hpy⟩ := (isCompact_julia hG).exists_infDist_eq_dist (nonempty_julia hP hG) p
  rcases le_or_gt (infDist p (juliaSet P)) (r / 4) with hnear | hfar
  · intro w hw
    obtain ⟨x, -, -, h⟩ := near a y hy (by rw [← hp, ← hpy]; linarith)
    have h1 := h S hS haS fun u hu => by
      have := dist_triangle ((ev P)^[m] u) p y
      have := hSr u hu
      linarith
    have h2 := h1 w hw
    have h3 := h1 a haS
    have h4 := dist_triangle_right w a x
    calc dist w a ≤ 2 * C * η := by linarith
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · set δ := infDist p (juliaSet P) with hδ
    have hδ0 : 0 < δ := by linarith
    obtain ⟨φ, hφ, hφf⟩ := chart_affine hP hδ0 m a (by
      intro l i hli hl w hw hw0
      have h1 : dist ((ev P)^[l] w) p < δ := by
        have := W_maps hw
        rwa [← Function.iterate_add_apply, hli, ← hp] at this
      have h2 : (ev P)^[l] w ∉ juliaSet P := ball_disjoint_julia (hδ ▸ le_rfl) h1
      have h3 := haway w hw0 (fun h => h2 ((julia_evn_iff hP hG l w).2 h)) l (by omega)
      have h4 := infDist_le_infDist_add_dist (s := juliaSet P) (x := (ev P)^[l] w) (y := p)
      linarith)
    rw [← hp] at hφf
    have hVc := W_compl_nonempty hP hG m a δ
    set V := W P m a δ with hV
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
    set ζ : ℂ := (3 / 4 : ℝ) * ((y - p) / δ) with hζ
    have hyp1 : ‖(y - p) / (δ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0, ← dist_eq_norm,
        dist_comm, ← hpy, div_self hδ0.ne']
    have hζn : ‖ζ‖ = 3 / 4 := by
      rw [hζ, norm_mul, hyp1, Complex.norm_real, mul_one]; norm_num
    have hζf : (ev P)^[m] (φ ζ) = p + (3 / 4 : ℝ) * (y - p) := by
      rw [hφf ζ (by rw [hζn]; norm_num), hζ]
      field_simp
    have hdist : dist ((ev P)^[m] (φ ζ)) y < r / 2 := by
      have h0 : p + ((3 / 4 : ℝ) : ℂ) * (y - p) - y = ((1 / 4 : ℝ) : ℂ) * (p - y) := by
        push_cast; ring
      rw [hζf, dist_eq_norm, h0, norm_mul, ← dist_eq_norm, ← hpy, Complex.norm_real]
      norm_num; linarith
    obtain ⟨x, hxJ, hxy, h⟩ := near (φ ζ) y hy hdist
    have h1 := h {φ ζ} isPreconnected_singleton rfl (fun w hw => by rw [hw]; exact hdist) _ rfl
    have hxV : x ∈ Vᶜ := by
      intro hx
      have := W_maps hx
      rw [hxy, ← hp, dist_comm, ← hpy] at this
      exact lt_irrefl _ this
    have h2 : infDist (φ ζ) Vᶜ ≤ C * η := (infDist_le_dist_of_mem hxV).trans h1
    have h3 := hD φ V a hφ hVc ζ 0 hζn.le (by norm_num)
    have h4 : infDist (φ 0) Vᶜ ≤ (1 + D) * C * η := by
      have h5 := infDist_le_infDist_add_dist (s := Vᶜ) (x := φ 0) (y := φ ζ)
      have h6 : D * infDist (φ ζ) Vᶜ ≤ D * (C * η) := by gcongr
      linarith
    intro w hw
    have hwV : w ∈ V := by
      refine subset_W hS haS (fun u hu => (hSr u hu).trans_lt ?_) hw
      linarith
    obtain ⟨z, hz, rfl⟩ := hφ.exists_of_mem hwV
    have hz2 : ‖z‖ ≤ 3 / 4 := by
      have h5 := hSr _ hw
      rw [hφf z hz, dist_rs_arg p hδ0.le] at h5
      have h6 : δ * ‖z‖ ≤ δ * (1 / 2) := by linarith
      have := le_of_mul_le_mul_left h6 hδ0
      linarith
    have h5 := hD φ V a hφ hVc 0 z (by norm_num) hz2
    rw [hφ.zero] at h5 h4
    calc _ ≤ _ := h5
      _ ≤ D * ((1 + D) * C * η) := by gcongr
      _ = D * ((1 + D) * C) * η := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Pullbacks are small when the inradii at Julia points are small. -/
private lemma cover_small (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (q : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r, 0 < r → ∀ k m, m ≤ k → Away P r k →
      (∀ x ∈ juliaSet P, Sep P r m x ∧ hits P r m x ≤ q) → ∀ η, 0 ≤ η →
      (∀ x ∈ juliaSet P, infDist x (W P m x r)ᶜ ≤ η) →
      ∀ x ∈ juliaSet P, ∀ w ∈ W P m x r, dist w x ≤ K * η := by
  classical
  obtain ⟨K₁, hK₁, hpiece⟩ := piece_small hP hG q
  obtain ⟨T, hT⟩ := exists_net (r := 1 / 16) (by norm_num)
  set N : ℕ := T.card * P.natDegree ^ q with hN
  refine ⟨N * (2 * K₁) + 1, by
      have : (0 : ℝ) ≤ N * (2 * K₁) := by positivity
      linarith, fun r hr k m hmk haway hsep η hη hin x hx w hw => ?_⟩
  set y := (ev P)^[m] x with hy
  have hyJ : y ∈ juliaSet P := (julia_evn_iff hP hG m x).2 hx
  set B : ℂ → Set ℂ := fun t => ball (y + (r : ℂ) * t) (r / 16) ∩ ball y r with hB
  have hBo : ∀ t, IsOpen (B t) := fun t => isOpen_ball.inter isOpen_ball
  have hBc : ∀ t, IsPreconnected (B t) := fun t =>
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  set p : ℂ → ℂ := fun t => if h : (B t).Nonempty then h.choose else 0 with hp
  have hpB : ∀ t, (B t).Nonempty → p t ∈ B t := fun t h => by
    simp only [hp]; rw [dite_eq_left h]; exact h.choose_spec
  choose F hFc hF using fun t => fibre_card hP hr (p t) m x (hsep x hx).1
  set S : ℂ × ℂ → Set ℂ := fun a => connectedComponentIn ((ev P)^[m] ⁻¹' B a.1) a.2 with hS
  have hWr : ∀ u ∈ W P m x r, (ev P)^[m] u ∈ ball y r := fun u hu => W_maps hu
  have hcov := cover_var (E := W P m x r) (isPreconnected_W _ _ _) (u := fun u => dist u x)
    (by fun_prop) (T.biUnion fun t => ({t} : Finset ℂ) ×ˢ F t) S
    (by
      intro u hu
      have h1 := hWr u hu
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      obtain ⟨t, ht, hut⟩ := hT (((ev P)^[m] u - y) / r) (by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_one hr,
          ← dist_eq_norm]; exact (mem_ball.1 h1).le)
      have huB : (ev P)^[m] u ∈ B t := by
        refine ⟨?_, h1⟩
        rw [mem_ball, dist_eq_norm]
        rw [dist_eq_norm] at hut
        have h2 : (ev P)^[m] u - (y + (r : ℂ) * t) = (r : ℂ) * (((ev P)^[m] u - y) / r - t) := by
          field_simp; ring
        rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        nlinarith
      have h3 := image_cc (evn_continuous P m) (evn_isOpenMap hP m) (evn_isClosedMap P m)
        (hBo t) (hBc t) (x := u) huB
      have h4 : p t ∈ (ev P)^[m] '' connectedComponentIn ((ev P)^[m] ⁻¹' B t) u := by
        rw [h3]; exact hpB t ⟨_, huB⟩
      obtain ⟨a, ha, hap⟩ := h4
      have haW : a ∈ W P m x r := by
        have h5 : W P m x r = W P m x r := rfl
        have h6 := (isPreconnected_connectedComponentIn (F := (ev P)^[m] ⁻¹' B t)
          (x := u)).subset_connectedComponentIn (mem_connectedComponentIn huB)
          (F := (ev P)^[m] ⁻¹' ball ((ev P)^[m] x) r)
          (fun v hv => (connectedComponentIn_subset _ _ hv).2) ha
        have h7 : connectedComponentIn ((ev P)^[m] ⁻¹' ball ((ev P)^[m] x) r) u = W P m x r :=
          (connectedComponentIn_eq hu).symm
        rwa [h7] at h6
      refine ⟨(t, a), Finset.mem_biUnion.2 ⟨t, ht, ?_⟩, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_singleton, true_and]
        exact hF t a haW hap
      · simp only [hS]
        rw [← connectedComponentIn_eq ha]
        exact mem_connectedComponentIn huB)
    (L := 2 * K₁ * η) (by positivity)
    (by
      rintro ⟨t, a⟩ - u hu huS v hv hvS
      simp only [hS] at huS hvS
      have h0 : (ev P)^[m] a ∈ B t := by
        by_contra h
        have h1 : connectedComponentIn ((ev P)^[m] ⁻¹' B t) a = ∅ := connectedComponentIn_eq_empty h
        rw [h1] at huS; exact huS
      have haS := mem_connectedComponentIn (F := (ev P)^[m] ⁻¹' B t) h0
      have h1 := hpiece r hr k m hmk haway hsep η hη hin a (by
        have h2 := infDist_le_dist_of_mem (x := (ev P)^[m] a) hyJ
        exact h2.trans_lt h0.2) _ isPreconnected_connectedComponentIn haS (fun w hw => by
          have h2 : (ev P)^[m] w ∈ B t :=
            connectedComponentIn_subset ((ev P)^[m] ⁻¹' B t) a hw
          have h3 := dist_triangle_right ((ev P)^[m] w) ((ev P)^[m] a) (y + (r : ℂ) * t)
          linarith [mem_ball.1 h2.1, mem_ball.1 h0.1])
      have h2 := h1 u huS
      have h3 := h1 v hvS
      have h4 := abs_dist_sub_le u v x
      have h5 := dist_triangle_right u v a
      linarith) hw (mem_W m x hr)
  rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at hcov
  have hcard : ((T.biUnion fun t => ({t} : Finset ℂ) ×ˢ F t).card : ℝ) ≤ N := by
    have : (T.biUnion fun t => ({t} : Finset ℂ) ×ˢ F t).card ≤ N := by
      refine Finset.card_biUnion_le_card_mul T _ _ fun t _ => ?_
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      exact (hFc t).trans (Nat.pow_le_pow_right (by omega) (hsep x hx).2)
    exact_mod_cast this
  calc dist w x ≤ _ := hcov
    _ ≤ N * (2 * K₁ * η) := by gcongr
    _ ≤ _ := by nlinarith

end

/-! ### Pullbacks of small discs meet each critical point at most once -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- The finite set of critical points. -/
private noncomputable def critSet (P : Polynomial ℂ) : Finset ℂ := P.derivative.roots.toFinset

private lemma mem_critSet (hP : 2 ≤ P.natDegree) {c : ℂ} :
    c ∈ critSet P ↔ P.derivative.eval c = 0 := by
  have hne : P.derivative ≠ 0 := by
    intro h
    have := Polynomial.derivative_eq_zero.1 h
    omega
  rw [critSet, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]

open scoped Classical in
/-- If no critical point is met twice, the number of hits is at most the number of critical
points. -/
private lemma hits_le (hP : 2 ≤ P.natDegree) {r : ℝ} (m : ℕ) : ∀ x : ℂ,
    (∀ c, P.derivative.eval c = 0 → ∀ l i l' i', l + i = m → l' + i' = m → 1 ≤ l → l < l' →
      c ∈ W P l ((ev P)^[i] x) r → c ∈ W P l' ((ev P)^[i'] x) r → False) →
    hits P r m x ≤ ((critSet P).filter fun c =>
      ∃ l i, l + i = m ∧ 1 ≤ l ∧ c ∈ W P l ((ev P)^[i] x) r).card := by
  induction m with
  | zero => intro x _; simp [hits]
  | succ m ih =>
    intro x h
    have h1 := ih (ev P x) fun c hc l i l' i' hl hl' h1 h2 hw hw' => by
      rw [← Function.iterate_succ_apply] at hw hw'
      exact h c hc l (i + 1) l' (i' + 1) (by omega) (by omega) h1 h2 hw hw'
    have hsub : ((critSet P).filter fun c =>
        ∃ l i, l + i = m ∧ 1 ≤ l ∧ c ∈ W P l ((ev P)^[i] (ev P x)) r) ⊆
        ((critSet P).filter fun c =>
        ∃ l i, l + i = m + 1 ∧ 1 ≤ l ∧ c ∈ W P l ((ev P)^[i] x) r) := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      obtain ⟨hc1, l, i, hli, hl, hw⟩ := hc
      rw [← Function.iterate_succ_apply] at hw
      exact ⟨hc1, l, i + 1, by omega, hl, hw⟩
    rw [hits]
    by_cases hc : ∃ c ∈ W P (m + 1) x r, P.derivative.eval c = 0
    · rw [ite_eq_left hc]
      obtain ⟨c, hcW, hc0⟩ := hc
      refine le_trans (Nat.add_le_add_right h1 1) (Finset.card_lt_card ?_)
      refine ⟨hsub, fun hcon => ?_⟩
      have hmem : c ∈ ((critSet P).filter fun c =>
          ∃ l i, l + i = m + 1 ∧ 1 ≤ l ∧ c ∈ W P l ((ev P)^[i] x) r) :=
        Finset.mem_filter.2 ⟨(mem_critSet hP).2 hc0, m + 1, 0, by omega, by omega, hcW⟩
      obtain ⟨-, l, i, hli, hl, hw⟩ := Finset.mem_filter.1 (hcon hmem)
      rw [← Function.iterate_succ_apply] at hw
      exact h c hc0 l (i + 1) (m + 1) 0 (by omega) (by omega) hl (by omega) hw hcW
    · rw [ite_eq_right hc, add_zero]
      exact h1.trans (Finset.card_le_card hsub)

/-- Quantitative form of nonrecurrence, together with the separation of critical points. -/
private lemma exists_sep_const (hP : 2 ≤ P.natDegree) (hN : CriticalPointsInJuliaNonrecurrent P) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ c ∈ juliaSet P, P.derivative.eval c = 0 → ∀ l, 1 ≤ l →
      ε ≤ dist ((ev P)^[l] c) c) ∧ ∀ c c', P.derivative.eval c = 0 → P.derivative.eval c' = 0 →
      c ≠ c' → ε ≤ dist c c' := by
  classical
  have h1 : ∀ c, ∃ ε : ℝ, 0 < ε ∧ (c ∈ juliaSet P → P.derivative.eval c = 0 → ∀ l, 1 ≤ l →
      ε ≤ dist ((ev P)^[l] c) c) := by
    intro c
    by_cases h : c ∈ juliaSet P ∧ P.derivative.eval c = 0
    · have h2 := hN c h.1 h.2
      rw [Metric.mem_closure_iff] at h2
      push Not at h2
      obtain ⟨ε, hε, h3⟩ := h2
      refine ⟨ε, hε, fun _ _ l hl => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
      rw [dist_comm]
      exact h3 _ ⟨n, rfl⟩
    · exact ⟨1, one_pos, fun a b => absurd ⟨a, b⟩ h⟩
  choose ε₁ hε₁ hε₁' using h1
  have h2 : ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ critSet P, ε ≤ ε₁ c := by
    rcases (critSet P).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun c hc => by rw [h] at hc; simp at hc⟩
    · obtain ⟨c, hc, hmin⟩ := (critSet P).exists_min_image ε₁ h
      exact ⟨ε₁ c, hε₁ c, hmin⟩
  have h3 : ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ critSet P, ∀ c' ∈ critSet P, c ≠ c' → ε ≤ dist c c' := by
    set D := ((critSet P) ×ˢ (critSet P)).filter fun p => p.1 ≠ p.2 with hD
    rcases D.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun c hc c' hc' hne => ?_⟩
      have : (c, c') ∈ D := by simp [hD, hc, hc', hne]
      rw [h] at this; simp at this
    · obtain ⟨p, hp, hmin⟩ := D.exists_min_image (fun p => dist p.1 p.2) h
      refine ⟨dist p.1 p.2, dist_pos.2 (by simpa [hD] using (Finset.mem_filter.1 hp).2),
        fun c hc c' hc' hne => hmin (c, c') (by simp [hD, hc, hc', hne])⟩
  obtain ⟨ε₂, h4, h5⟩ := h2
  obtain ⟨ε₃, h6, h7⟩ := h3
  refine ⟨min ε₂ ε₃, lt_min h4 h6, fun c hc hc0 l hl => ?_, fun c c' hc hc' hne => ?_⟩
  · exact (min_le_left _ _).trans ((h5 c ((mem_critSet hP).2 hc0)).trans (hε₁' c hc hc0 l hl))
  · exact (min_le_right _ _).trans (h7 c ((mem_critSet hP).2 hc) c' ((mem_critSet hP).2 hc') hne)

/-- Pullbacks of small discs centred at Julia points meet each critical point at most once. -/
private theorem pullback_control (hP : 2 ≤ P.natDegree) (hG : IsGreen P G)
    (hN : CriticalPointsInJuliaNonrecurrent P) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ r, 0 < r → r ≤ r₀ → ∀ k, Away P r k → ∀ m ≤ k,
      ∀ x ∈ juliaSet P, Sep P r m x ∧ hits P r m x ≤ (critSet P).card := by
  classical
  obtain ⟨ε₀, hε₀, hrec, hsepc⟩ := exists_sep_const hP hN
  obtain ⟨K, hK1, hK⟩ := cover_small hP hG (critSet P).card
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := small_comp hP hG 1 (ε := ε₀ / 4) (by positivity)
  set ε := min ρ₁ (ε₀ / 4) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨M, hM⟩ := inradius_small hP hG (η := ε / K) (by positivity)
  choose ρ hρ hρ' using fun m => small_comp hP hG m hε0
  obtain ⟨ρ₂, hρ₂, hρ₂'⟩ : ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ m < M, ρ₂ ≤ ρ m := by
    rcases Nat.eq_zero_or_pos M with h | h
    · exact ⟨1, one_pos, fun m hm => by omega⟩
    · obtain ⟨m, -, hmin⟩ := (Finset.range M).exists_min_image ρ ⟨0, Finset.mem_range.2 h⟩
      exact ⟨ρ m, hρ m, fun m' hm' => hmin m' (Finset.mem_range.2 hm')⟩
  refine ⟨min 1 ρ₂, by positivity, min_le_left _ _, fun r hr hr0 k haway => ?_⟩
  have hr1 : r ≤ 1 := hr0.trans (min_le_left _ _)
  have hr2 : r ≤ ρ₂ := hr0.trans (min_le_right _ _)
  suffices h : ∀ m ≤ k, ∀ x ∈ juliaSet P, (Sep P r m x ∧ hits P r m x ≤ (critSet P).card) ∧
      ∀ w ∈ W P m x r, dist w x ≤ ε from fun m hm x hx => (h m hm x hx).1
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmk
    have hJ : ∀ i, ∀ x ∈ juliaSet P, (ev P)^[i] x ∈ juliaSet P := fun i x hx =>
      (julia_evn_iff hP hG i x).2 hx
    -- all pullbacks up to this level have diameter below the separation constant
    have hlev : ∀ x ∈ juliaSet P, ∀ l i, l + i = m → 1 ≤ l → ∀ w ∈ W P l ((ev P)^[i] x) r,
        dist w ((ev P)^[i] x) ≤ ε₀ / 4 := by
      intro x hx l i hli hl w hw
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
        refine (hρ₁' x hx (W P (n + 1) x r) (isPreconnected_W _ _ _) (mem_W _ _ hr)
          (fun u hu => ?_) w hw).le
        have h1 : ev P u ∈ W P n (ev P x) r := by
          rw [← W_image hP n x hr]; exact mem_image_of_mem _ hu
        have h2 := (ih n (by omega) (by omega) (ev P x) (hJ 1 x hx)).2 _ h1
        exact h2.trans (min_le_left _ _)
      · exact ((ih l (by omega) (by omega) _ (hJ i x hx)).2 w hw).trans (min_le_right _ _)
    have hcJ : ∀ x ∈ juliaSet P, ∀ l i, l + i = m → ∀ c ∈ W P l ((ev P)^[i] x) r,
        P.derivative.eval c = 0 → c ∈ juliaSet P := by
      intro x hx l i hli c hc hc0
      by_contra h
      have h1 := haway c hc0 h l (by omega)
      have h2 := W_maps hc
      have h3 := infDist_le_dist_of_mem (x := (ev P)^[l] c) (hJ l _ (hJ i x hx))
      linarith
    have hfirst : ∀ x ∈ juliaSet P, Sep P r m x ∧ hits P r m x ≤ (critSet P).card := by
      intro x hx
      constructor
      · intro l i hli hl w hw w' hw' hw0 hw0'
        by_contra hne
        have h1 := hsepc w w' hw0 hw0' hne
        have h2 := hlev x hx l i hli hl w hw
        have h3 := hlev x hx l i hli hl w' hw'
        have h4 := dist_triangle_right w w' ((ev P)^[i] x)
        linarith
      · refine (hits_le hP m x fun c hc l i l' i' hli hli' hl hll hcl hcl' => ?_).trans
          (Finset.card_filter_le _ _)
        obtain ⟨n, rfl⟩ : ∃ n, l' = l + n := ⟨l' - l, by omega⟩
        have h1 : (ev P)^[n] c ∈ W P l ((ev P)^[i] x) r := by
          have h2 := W_image_add hP l n ((ev P)^[i'] x) hr
          rw [← Function.iterate_add_apply, show n + i' = i by omega] at h2
          rw [← h2]; exact mem_image_of_mem _ hcl'
        have h2 := hlev x hx l i hli hl _ h1
        have h3 := hlev x hx l i hli hl _ hcl
        have h4 := dist_triangle_right ((ev P)^[n] c) c ((ev P)^[i] x)
        have h5 := hrec c (hcJ x hx l i hli c hcl hc) hc n (by omega)
        linarith
    intro x hx
    refine ⟨hfirst x hx, fun w hw => ?_⟩
    rcases lt_or_ge m M with hmM | hmM
    · refine (hρ' m x hx (W P m x r) (isPreconnected_W _ _ _) (mem_W _ _ hr) (fun u hu => ?_)
        w hw).le
      exact (W_maps hu).le.trans (hr2.trans (hρ₂' m hmM))
    · have h1 := hK r hr k m hmk haway hfirst (ε / K) (by positivity)
        (fun x hx => hM m hmM x hx r hr1) x hx w hw
      rwa [mul_div_cancel₀ _ (by linarith : K ≠ 0)] at h1

end

/-! ### Bounded branching gives doubling -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- Bounded branching of the pullbacks of a disc of fixed size gives the doubling property. -/
private theorem doubling_of_control (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) {q : ℕ} (hctl : ∀ m, ∀ x ∈ juliaSet P, Sep P r m x ∧ hits P r m x ≤ q) :
    Doubling P G := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_normalised hP hG 1
  obtain ⟨σ, hσ, hσ1, hcore⟩ := core_small hP hG q (κ := 1 / 32) (by norm_num)
  obtain ⟨e, he, hsmall⟩ := small_green hP hG (η := σ * r / 2) (by positivity)
  obtain ⟨B, hB0, hB⟩ := gmax_upper hG 1
  by_contra hcon
  rw [Doubling] at hcon
  push Not at hcon
  choose x' hx' s' hs' hs1' hlt' using fun j : ℕ => hcon ((j : ℝ) + 1) (by
    have : (0 : ℝ) ≤ j := by positivity
    linarith)
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (C₀ / e)
  set x : ℕ → ℂ := fun j => x' (j₀ + j) with hx
  set s : ℕ → ℝ := fun j => s' (j₀ + j) with hs
  have hxJ : ∀ j, x j ∈ juliaSet P := fun j => hx' _
  have hs0 : ∀ j, 0 < s j := fun j => hs' _
  have hs1 : ∀ j, s j ≤ 1 := fun j => hs1' _
  choose n hn1 hn2 using fun j => hC₀ _ (hxJ j) (s j) (hs0 j) (hs1 j)
  have hd0 : ∀ k : ℕ, (0 : ℝ) < (P.natDegree : ℝ) ^ k := fun k =>
    pow_pos (by linarith [degree_two hP]) k
  have hhalf : ∀ j, (P.natDegree : ℝ) ^ n j * gmax G (x j) (s j / 2) ≤
      C₀ * (1 / (((j₀ + j : ℕ) : ℝ) + 1)) := by
    intro j
    have h1 := (hlt' (j₀ + j)).le
    have h2 : (0 : ℝ) < ((j₀ + j : ℕ) : ℝ) + 1 := by positivity
    rw [mul_one_div, le_div_iff₀ h2]
    calc _ = (P.natDegree : ℝ) ^ n j * ((((j₀ + j : ℕ) : ℝ) + 1) * gmax G (x j) (s j / 2)) := by
          ring
      _ ≤ (P.natDegree : ℝ) ^ n j * gmax G (x j) (s j) := by gcongr
      _ ≤ _ := hn2 j
  have hhalf' : ∀ j, (P.natDegree : ℝ) ^ n j * gmax G (x j) (s j / 2) ≤ e := by
    intro j
    refine (hhalf j).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at hj₀
    push_cast
    have : (0 : ℝ) ≤ j := by positivity
    nlinarith
  -- the discs of radius `8 s` stay in the pullback
  have hbig : ∀ j, ∀ w, dist w (x j) < 8 * s j → w ∈ W P (n j) (x j) r := by
    intro j w hw
    have hsj := hs0 j
    have h1 : closedBall (x j) (s j / 4) ⊆ W P (n j) (x j) (σ * r) := by
      refine subset_W (convex_closedBall _ _).isPreconnected (mem_closedBall_self (by positivity))
        fun u hu => ?_
      have hs2 : (((s j / 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hsj).ne'
      have h2 := hsmall (x j) (hxJ j) (s j / 2) (half_pos hsj) (n j) (hhalf' j)
        ((u - x j) / ((s j / 2 : ℝ) : ℂ)) (by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hsj),
            div_le_iff₀ (half_pos hsj), ← dist_eq_norm]
          rw [mem_closedBall] at hu; linarith)
      simp only [rs] at h2
      rw [mul_div_cancel₀ _ hs2, add_sub_cancel, mul_zero, add_zero] at h2
      have : 0 < σ * r := by positivity
      linarith
    have h2 : x j + ((s j / 4 : ℝ) : ℂ) ∈ closedBall (x j) (s j / 4) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have h3 := hcore r hr (n j) (x j) (hctl _ _ (hxJ j)).1 (hctl _ _ (hxJ j)).2 _ (h1 h2)
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at h3
    by_contra h
    have h4 := infDist_le_dist_of_mem (x := x j) (s := (W P (n j) (x j) r)ᶜ) h
    rw [dist_comm] at h4
    linarith
  have hbd : ∀ j, ∀ z ∈ ball (0 : ℂ) 1, G (rs P (n j) (x j) (2 * s j) z) ≤ B := by
    intro j z hz
    have hsj := hs0 j
    have h1 := W_maps (hbig j (x j + ((2 * s j : ℝ) : ℂ) * z) (by
      rw [dist_rs_arg _ (by positivity)]
      rw [mem_ball_zero_iff] at hz; nlinarith))
    exact hB _ ((julia_evn_iff hP hG (n j) (x j)).2 (hxJ j)) _ (h1.le.trans hr1)
  obtain ⟨φ, hφ, F, hF, hlim⟩ := rs_subseq hG n x (fun j => 2 * s j) hbd
  have hF0 : F 0 ∈ juliaSet P := limit_zero_mem hP hG (fun j => hxJ (φ j)) hlim
  have hzero : ∀ z ∈ ball (0 : ℂ) (1 / 4), G (F z) = 0 := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
    refine le_antisymm ?_ (hG.nonneg _)
    have h2 : Tendsto (fun j : ℕ => C₀ * (1 / (((j₀ + φ j : ℕ) : ℝ) + 1))) atTop (𝓝 (C₀ * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop_mono
        (fun j => Nat.le_add_left _ _) hφ.tendsto_atTop)).const_mul C₀
    rw [mul_zero] at h2
    refine le_of_tendsto_of_tendsto' ((hG.cont.tendsto _).comp (hlim.tendsto_at hz1)) h2
      fun j => ?_
    have hsj := hs0 (φ j)
    refine le_trans ?_ (hhalf (φ j))
    simp only [Function.comp]
    refine (green_rs_le hG _ _ (by positivity) (mem_ball_zero_iff.1 hz).le).trans (le_of_eq ?_)
    congr 2; ring
  choose z hz hzG using fun j => exists_green_rs hG (n (φ j)) (x (φ j))
    (by have := hs0 (φ j); positivity : 0 < 2 * s (φ j)) (r := 1 / 2) (by norm_num)
  obtain ⟨a, ha, ψ, hψ, hza⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).tendsto_subseq
    (fun j => mem_closedBall_zero_iff.2 (hz j))
  have ha1 : a ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ha
  have h1 : 1 ≤ G (F a) := by
    refine ge_of_tendsto' ((hG.cont.tendsto _).comp (lim_comp (F := fun j =>
      rs P (n (φ (ψ j))) (x (φ (ψ j))) (2 * s (φ (ψ j)))) hF (lim_subseq hlim hψ) ha1 hza))
      fun j => ?_
    simp only [Function.comp, hzG]
    rw [show 2 * s (φ (ψ j)) * (1 / 2) = s (φ (ψ j)) by ring]
    exact hn1 _
  rw [limit_const hG hF hF0 (by norm_num) hzero a ha1, julia_green hG hF0] at h1
  norm_num at h1

end

/-! ### A linear estimate in the interior of the filled Julia set -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- Every component of the basin is unbounded. -/
private lemma component_unbounded (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {ξ : ℂ}
    (hξ : ξ ∈ basinOfInfinity P) (R : ℝ) :
    ∃ w ∈ connectedComponentIn (basinOfInfinity P) ξ, R < ‖w‖ := by
  by_contra hcon
  push Not at hcon
  set V := connectedComponentIn (basinOfInfinity P) ξ with hV
  have hVo : IsOpen V := (isOpen_basin hG).connectedComponentIn
  have hc : IsCompact (closure V) := by
    refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure ?_
    exact closure_minimal (fun w hw => mem_closedBall_zero_iff.2 (hcon w hw)) isClosed_closedBall
  have hξV : ξ ∈ V := mem_connectedComponentIn hξ
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn ⟨ξ, subset_closure hξV⟩ hG.cont.continuousOn
  have hzA : z ∈ basinOfInfinity P :=
    (hG.pos_iff z).1 (((hG.pos_iff ξ).2 hξ).trans_le (hmax (subset_closure hξV)))
  have hzV : z ∈ V := mem_cc_of_closure hξ hz hzA
  refine no_localMax hP hG hzA ?_
  filter_upwards [hVo.mem_nhds hzV] with w hw using hmax (subset_closure hw)

/-- There is a continuous square root of `w - ξ` on the complement of the basin of infinity. -/
private def HasRoot (P : Polynomial ℂ) (ξ : ℂ) : Prop :=
  ∃ σ : ℂ → ℂ, ContinuousOn σ (basinOfInfinity P)ᶜ ∧ ∀ w ∉ basinOfInfinity P, σ w ^ 2 = w - ξ

private lemma sq_cpow_half (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  simp

private lemma one_add_mem_slit {u : ℂ} (hu : ‖u‖ < 1) : 1 + u ∈ Complex.slitPlane := by
  refine Or.inl ?_
  rw [Complex.add_re, Complex.one_re]
  linarith [(abs_le.1 (Complex.abs_re_le_norm u)).1]

private lemma HasRoot.step (hG : IsGreen P G) {ξ ξ' : ℂ} (hξ : ξ ∈ basinOfInfinity P)
    (h : HasRoot P ξ) (hd : dist ξ' ξ < infDist ξ (juliaSet P)) : HasRoot P ξ' := by
  obtain ⟨σ, hσ, hσ2⟩ := h
  have hfar : ∀ w ∉ basinOfInfinity P, infDist ξ (juliaSet P) ≤ ‖w - ξ‖ := by
    intro w hw
    by_contra h
    refine hw (ball_subset_basin hG hξ le_rfl ?_)
    rw [mem_ball, dist_eq_norm]; exact not_le.1 h
  have hne : ∀ w ∉ basinOfInfinity P, w - ξ ≠ 0 := by
    intro w hw h
    exact hw (sub_eq_zero.1 h ▸ hξ)
  have hsl : ∀ w ∉ basinOfInfinity P, (w - ξ') / (w - ξ) ∈ Complex.slitPlane := by
    intro w hw
    have h1 : (w - ξ') / (w - ξ) = 1 + (ξ - ξ') / (w - ξ) := by
      have := hne w hw
      field_simp; ring
    rw [h1]
    refine one_add_mem_slit ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne w hw)), ← dist_eq_norm, dist_comm]
    exact hd.trans_le (hfar w hw)
  refine ⟨fun w => σ w * ((w - ξ') / (w - ξ)) ^ (1 / 2 : ℂ), hσ.mul ?_, fun w hw => ?_⟩
  · refine ContinuousOn.cpow_const ?_ hsl
    exact (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) hne
  · rw [mul_pow, hσ2 w hw, sq_cpow_half, mul_div_cancel₀ _ (hne w hw)]

private lemma hasRoot (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {ξ : ℂ}
    (hξ : ξ ∈ basinOfInfinity P) :
    HasRoot P ξ := by
  obtain ⟨R, hR1, hR⟩ := green_bdd hG 0
  obtain ⟨ξ₁, hξ₁, hξ₁R⟩ := component_unbounded hP hG hξ R
  have hbase : HasRoot P ξ₁ := by
    have h0 : ξ₁ ≠ 0 := by rintro rfl; rw [norm_zero] at hξ₁R; linarith
    have hsl : ∀ w ∉ basinOfInfinity P, 1 + -(w / ξ₁) ∈ Complex.slitPlane := fun w hw => by
      refine one_add_mem_slit ?_
      rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 h0)]
      exact (hR w ((hG.zero_iff w).2 hw).le).trans_lt hξ₁R
    refine ⟨fun w => (-ξ₁) ^ (1 / 2 : ℂ) * (1 + -(w / ξ₁)) ^ (1 / 2 : ℂ),
      continuousOn_const.mul (ContinuousOn.cpow_const ?_ hsl), fun w _ => ?_⟩
    · exact continuousOn_const.add (continuousOn_id.div_const _).neg
    · rw [mul_pow, sq_cpow_half, sq_cpow_half]; field_simp; ring
  have hsubA := connectedComponentIn_subset (basinOfInfinity P) ξ
  refine (isPreconnected_connectedComponentIn (F := basinOfInfinity P) (x := ξ)).induction₂'
    (fun a b => HasRoot P a → HasRoot P b) (fun a ha => ?_) (fun a b c _ _ _ h1 h2 h => h2 (h1 h))
    hξ₁ (mem_connectedComponentIn hξ) hbase
  have h0 : 0 < infDist a (juliaSet P) :=
    infDist_julia_pos hP hG fun h => julia_notMem hG h (hsubA ha)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos h0))]
    with b hb hba
  rw [mem_ball] at hba
  refine ⟨fun h => h.step hG (hsubA ha) (by linarith), fun h => h.step hG (hsubA hb) ?_⟩
  have h1 := infDist_le_infDist_add_dist (s := juliaSet P) (x := a) (y := b)
  rw [dist_comm] at h1 ⊢
  linarith

/-- Holomorphic maps of the disc into the interior of the filled Julia set move points by at most
a multiple of the distance to the Julia set. -/
private lemma disc_linear (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hA : ∀ z ∈ ball (0 : ℂ) 1, h z ∉ basinOfInfinity P) (h0J : h 0 ∉ juliaSet P) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 30) : dist (h z) (h 0) ≤ 16 * infDist (h 0) (juliaSet P) := by
  have hmem0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set δ := infDist (h 0) (juliaSet P) with hδ
  have hδ0 : 0 < δ := infDist_julia_pos hP hG h0J
  obtain ⟨y, hy, hyd⟩ := (isCompact_julia hG).exists_infDist_eq_dist (nonempty_julia hP hG) (h 0)
  obtain ⟨ξ, hξy, hξ⟩ := exists_basin_near hG hy hδ0
  have hballA : ∀ w ∈ ball (h 0) δ, w ∉ basinOfInfinity P := fun w hw hwA =>
    hA 0 hmem0 (subset_basin_of_connected hG (convex_ball _ _).isPreconnected
      (fun u hu => ball_disjoint_julia le_rfl hu) hw hwA (mem_ball_self hδ0))
  have hξ1 : δ ≤ ‖h 0 - ξ‖ := by
    by_contra hcon
    refine hballA ξ ?_ hξ
    rw [mem_ball, dist_comm, dist_eq_norm]; exact not_le.1 hcon
  have hξ2 : ‖h 0 - ξ‖ ≤ 2 * δ := by
    rw [← dist_eq_norm]
    have := dist_triangle (h 0) y ξ
    rw [mem_ball, dist_comm] at hξy
    linarith
  obtain ⟨σ, hσ, hσ2⟩ := hasRoot hP hG hξ
  set u : ℂ → ℂ := fun z => σ (h z) with hu
  have hu2 : ∀ z ∈ ball (0 : ℂ) 1, u z ^ 2 = h z - ξ := fun z hz => hσ2 _ (hA z hz)
  have hune : ∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0 := fun z hz h0 => by
    have := hu2 z hz
    rw [h0, zero_pow two_ne_zero] at this
    exact hA z hz ((sub_eq_zero.1 this.symm) ▸ hξ)
  have huc : ContinuousOn u (ball 0 1) := hσ.comp hh.continuousOn hA
  have hud : DifferentiableOn ℂ u (ball 0 1) := fun z hz => by
    refine (lift_diff (f := fun w => w ^ 2) (h := fun z => h z - ξ) (f' := 2 * u z)
      (huc.continuousAt (isOpen_ball.mem_nhds hz)) ?_ ?_ ?_ ?_).differentiableWithinAt
    · filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hu2 w hw
    · exact (hh.differentiableAt (isOpen_ball.mem_nhds hz)).sub_const _
    · exact mul_ne_zero two_ne_zero (hune z hz)
    · simpa using hasStrictDerivAt_pow 2 (u z)
  set u₀ := u 0 with hu₀
  set ρ := ‖u₀‖ with hρ
  have hρ2 : ρ ^ 2 = ‖h 0 - ξ‖ := by rw [hρ, ← norm_pow, hu2 0 hmem0]
  have hρ0 : 0 < ρ := norm_pos_iff.2 (hune 0 hmem0)
  -- the root avoids a disc around `-u₀`
  have homit : ∀ z ∈ ball (0 : ℂ) 1, δ / 16 ≤ ‖u z + u₀‖ ^ 2 := by
    intro z hz
    by_contra hcon
    push Not at hcon
    set t := ‖u z + u₀‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have hdiff : h z - h 0 = (u z + u₀) * (u z - u₀) := by
      have h1 := hu2 z hz
      have h2 := hu2 0 hmem0
      linear_combination h2 - h1
    have h1 : ‖u z - u₀‖ ≤ t + 2 * ρ := by
      have : u z - u₀ = (u z + u₀) - 2 * u₀ := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]; norm_num [ht, hρ]
    have h2 : 2 * t * ρ ≤ 3 / 4 * δ := by
      refine abs_le_of_sq_le_sq' (a := 2 * t * ρ) ?_ (by positivity) |>.2
      have : t ^ 2 * ρ ^ 2 ≤ δ / 16 * (2 * δ) := by rw [hρ2]; gcongr
      nlinarith
    have h3 : ‖h z - h 0‖ < δ := by
      rw [hdiff, norm_mul]
      calc t * ‖u z - u₀‖ ≤ t * (t + 2 * ρ) := by gcongr
        _ < δ := by nlinarith
    -- the root along the segment
    set v : ℝ → ℂ := fun τ => σ (h 0 + (τ : ℂ) * (h z - h 0)) / u₀ with hv
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, h 0 + (τ : ℂ) * (h z - h 0) ∈ ball (h 0) δ := by
      intro τ hτ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hτ.1]
      have := norm_nonneg (h z - h 0)
      nlinarith [hτ.2]
    have hvc : ContinuousOn v (Icc 0 1) := by
      refine ContinuousOn.div_const (hσ.comp (by fun_prop) fun τ hτ => hballA _ (hseg τ hτ)) _
    have hvre : ∀ τ ∈ Icc (0 : ℝ) 1, (v τ).re ≠ 0 := by
      intro τ hτ h0
      have h4 : v τ ^ 2 = 1 + (τ : ℂ) * (h z - h 0) / (h 0 - ξ) := by
        have h5 := hσ2 _ (hballA _ (hseg τ hτ))
        have h6 := hu2 0 hmem0
        have h7 : h 0 - ξ ≠ 0 := by rw [← h6]; exact pow_ne_zero _ (hune 0 hmem0)
        simp only [hv]
        rw [div_pow, h5, show u₀ ^ 2 = h 0 - ξ from h6]
        field_simp; ring
      have h5 : 0 < (v τ ^ 2).re := by
        rw [h4]
        have h6 : ‖(τ : ℂ) * (h z - h 0) / (h 0 - ξ)‖ < 1 := by
          rw [norm_div, div_lt_one (by linarith)]
          refine lt_of_lt_of_le ?_ hξ1
          have := mem_ball.1 (hseg τ hτ)
          rwa [dist_eq_norm, add_sub_cancel_left] at this
        rw [Complex.add_re, Complex.one_re]
        linarith [(abs_le.1 (Complex.abs_re_le_norm ((τ : ℂ) * (h z - h 0) / (h 0 - ξ)))).1]
      rw [pow_two, Complex.mul_re, h0] at h5
      nlinarith [mul_self_nonneg (v τ).im]
    have hv0 : (v 0).re = 1 := by
      simp only [hv]; rw [Complex.ofReal_zero, zero_mul, add_zero]
      rw [show σ (h 0) = u₀ from rfl, div_self (hune 0 hmem0), Complex.one_re]
    have hv1 : (v 1).re < 0 := by
      have h4 : v 1 = (u z + u₀) / u₀ - 1 := by
        simp only [hv]; rw [Complex.ofReal_one, one_mul, add_sub_cancel]
        rw [show σ (h z) = u z from rfl, add_div, div_self (hune 0 hmem0), add_sub_cancel_right]
      rw [h4, Complex.sub_re, Complex.one_re]
      have h5 : ‖(u z + u₀) / u₀‖ < 1 := by
        rw [norm_div, div_lt_one hρ0]
        refine lt_of_pow_lt_pow_left₀ 2 hρ0.le ?_
        rw [hρ2]; linarith
      linarith [(abs_le.1 (Complex.abs_re_le_norm ((u z + u₀) / u₀))).2]
    obtain ⟨τ, hτ, hτ0⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.2 zero_le_one)
      (left_mem_Icc.2 zero_le_one) (f := fun τ => (v τ).re)
      (Complex.continuous_re.comp_continuousOn hvc) (show (0 : ℝ) ∈ Icc _ _ from
        ⟨hv1.le, by rw [hv0]; norm_num⟩)
    exact hvre τ hτ hτ0
  have hsumne : ∀ z ∈ ball (0 : ℂ) 1, u z + u₀ ≠ 0 := fun z hz h0 => by
    have := homit z hz
    rw [h0, norm_zero] at this; linarith
  set s : ℂ → ℂ := fun z => (u z - u₀) / (u z + u₀) with hs
  have hsd : DifferentiableOn ℂ s (ball 0 1) := (hud.sub_const _).div (hud.add_const _) hsumne
  have hs0 : s 0 = 0 := by simp [hs, hu₀]
  have hsb : ∀ z ∈ ball (0 : ℂ) 1, ‖s z‖ ≤ 13 := by
    intro z hz
    have h1 := homit z hz
    have h2 := hsumne z hz
    simp only [hs]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h2)]
    have h3 : ‖u z - u₀‖ ≤ ‖u z + u₀‖ + 2 * ρ := by
      have : u z - u₀ = (u z + u₀) - 2 * u₀ := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]; norm_num [hρ]
    have h4 : 2 * ρ ≤ 12 * ‖u z + u₀‖ := by
      refine abs_le_of_sq_le_sq' (a := 2 * ρ) ?_ (by positivity) |>.2
      nlinarith
    linarith
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hsz := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 13) hsd (fun w hw => by
    rw [hs0, mem_closedBall_zero_iff]; exact hsb w hw) hz1
  rw [hs0, dist_zero_right, dist_zero_right, div_one] at hsz
  have hsz2 : ‖s z‖ ≤ 1 / 2 := by linarith
  have h1 : u z - u₀ = s z * (u z + u₀) := by
    simp only [hs]; rw [div_mul_cancel₀ _ (hsumne z hz1)]
  have h2 : ‖u z - u₀‖ ≤ 1 / 2 * ‖u z + u₀‖ := by rw [h1, norm_mul]; gcongr
  have h3 : ‖u z + u₀‖ ≤ ‖u z - u₀‖ + 2 * ρ := by
    have : u z + u₀ = (u z - u₀) + 2 * u₀ := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]; norm_num [hρ]
  have hdiff : h z - h 0 = (u z + u₀) * (u z - u₀) := by
    have h1 := hu2 z hz1
    have h2 := hu2 0 hmem0
    linear_combination h2 - h1
  rw [dist_eq_norm, hdiff, norm_mul]
  calc ‖u z + u₀‖ * ‖u z - u₀‖ ≤ (4 * ρ) * (2 * ρ) := by gcongr <;> linarith
    _ = 8 * ρ ^ 2 := by ring
    _ ≤ _ := by rw [hρ2]; linarith

/-- The images under iteration of two points of a connected open set that misses the basin of
infinity and the Julia set are at a distance at most a constant multiple of the distance to the
Julia set. -/
private lemma orbit_linear (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUA : ∀ w ∈ U, w ∉ basinOfInfinity P)
    (hUJ : ∀ w ∈ U, w ∉ juliaSet P) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, dist ((ev P)^[n] b) ((ev P)^[n] a) ≤
      C * infDist ((ev P)^[n] a) (juliaSet P) := by
  have hloc : ∀ x R₀, 0 < R₀ → ball x R₀ ⊆ U → ∀ y, dist y x ≤ R₀ / 30 → ∀ n,
      dist ((ev P)^[n] y) ((ev P)^[n] x) ≤ 16 * infDist ((ev P)^[n] x) (juliaSet P) := by
    intro x R₀ hR₀ hsub y hy n
    have hR₀c : (R₀ : ℂ) ≠ 0 := by exact_mod_cast hR₀.ne'
    have hin : ∀ z ∈ ball (0 : ℂ) 1, x + (R₀ : ℂ) * z ∈ U := fun z hz => hsub (by
      rw [mem_ball, dist_rs_arg x hR₀.le]
      rw [mem_ball_zero_iff] at hz; nlinarith)
    have h1 := disc_linear hP hG (h := rs P n x R₀) (rs_differentiable _ _ _).differentiableOn
      (fun z hz => by
        simp only [rs]; rw [basin_evn_iff hP hG]; exact hUA _ (hin z hz))
      (by rw [rs_zero, julia_evn_iff hP hG]
          exact hUJ _ (hsub (mem_ball_self hR₀))) (z := (y - x) / R₀) (by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀, div_le_iff₀ hR₀,
          ← dist_eq_norm]; linarith)
    rw [rs_zero] at h1
    simpa [rs, mul_div_cancel₀ _ hR₀c] using h1
  refine hUc.induction₂' (fun a b => ∃ C : ℝ, 0 ≤ C ∧ ∀ n, dist ((ev P)^[n] b) ((ev P)^[n] a) ≤
      C * infDist ((ev P)^[n] a) (juliaSet P)) (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => ?_) ha hb
  · obtain ⟨R₀, hR₀, hsub⟩ := Metric.isOpen_iff.1 hU x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (show 0 < R₀ / 60 by positivity))]
      with y hy
    rw [mem_ball] at hy
    refine ⟨⟨16, by norm_num, hloc x R₀ hR₀ hsub y (by linarith)⟩,
      ⟨16, by norm_num, hloc y (R₀ / 2) (by positivity) ?_ x (by rw [dist_comm]; linarith)⟩⟩
    refine subset_trans (ball_subset_ball' ?_) hsub
    linarith
  · obtain ⟨C, hC, h1⟩ := h1
    obtain ⟨D, hD, h2⟩ := h2
    refine ⟨D * (1 + C) + C, by positivity, fun n => ?_⟩
    have h3 := h1 n
    have h4 := h2 n
    have h5 := dist_triangle ((ev P)^[n] z) ((ev P)^[n] y) ((ev P)^[n] x)
    have h6 := infDist_le_infDist_add_dist (s := juliaSet P) (x := (ev P)^[n] y)
      (y := (ev P)^[n] x)
    have h7 : D * infDist ((ev P)^[n] y) (juliaSet P) ≤
        D * ((1 + C) * infDist ((ev P)^[n] x) (juliaSet P)) := by gcongr; linarith
    linarith

end

/-! ### Orbits that approach a fixed point of the Julia set -/

section

private lemma exp_dist (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Powers of a unit complex number that is not a root of unity come close to every point of the
unit circle within a bounded number of steps. -/
private lemma dense_powers {l : ℂ} (hl : ‖l‖ = 1) (hroot : ∀ m : ℕ, 0 < m → l ^ m ≠ 1) {c : ℝ}
    (hc : 0 < c) : ∃ M : ℕ, ∀ ω : ℂ, ‖ω‖ = 1 → ∃ m ≤ M, ‖l ^ m - ω‖ < c := by
  have harg : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
  have h1 : ∀ᶠ t in 𝓝 (1 : ℂ), |Complex.arg t| < c := by
    have := harg.tendsto
    rw [Complex.arg_one] at this
    have h2 := (continuous_abs.tendsto (0 : ℝ)).comp this
    rw [abs_zero] at h2
    exact h2.eventually (gt_mem_nhds hc)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨b, -, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    (x := fun n : ℕ => l ^ n) (fun n => by rw [mem_sphere_zero_iff_norm, norm_pow, hl, one_pow])
  obtain ⟨N, hN⟩ := (hlim.eventually (ball_mem_nhds b (half_pos hη))).exists_forall_of_atTop
  have h3 := hN N le_rfl
  have h4 := hN (N + 1) (Nat.le_succ N)
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  set k := φ (N + 1) - φ N with hk
  have hk0 : 0 < k := by omega
  set t := l ^ k with ht
  have htn : ‖t‖ = 1 := by rw [ht, norm_pow, hl, one_pow]
  have ht1 : dist t 1 < η := by
    have h5 : l ^ φ (N + 1) - l ^ φ N = l ^ φ N * (t - 1) := by
      rw [ht, mul_sub, ← pow_add, mul_one, show φ N + k = φ (N + 1) by omega]
    have h6 := dist_triangle_right (l ^ φ (N + 1)) (l ^ φ N) b
    rw [dist_eq_norm, h5, norm_mul, norm_pow, hl, one_pow, one_mul] at h6
    rw [dist_eq_norm]
    simp only [Function.comp] at h3 h4
    linarith
  set θ := Complex.arg t with hθ
  have hθc : |θ| < c := h2 ht1
  have hte : t = Complex.exp (θ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I t
    rw [htn, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hθ0 : θ ≠ 0 := by
    intro h
    rw [h, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hte
    exact hroot k hk0 hte
  refine ⟨k * ⌊2 * Real.pi / |θ|⌋₊, fun ω hω => ?_⟩
  -- an argument of `ω` with the sign of `θ`
  obtain ⟨α, hα, hα0, hα1⟩ : ∃ α : ℝ, ω = Complex.exp (α * Complex.I) ∧ 0 ≤ α / θ ∧
      |α| ≤ 2 * Real.pi := by
    have h5 := Complex.norm_mul_exp_arg_mul_I ω
    rw [hω, Complex.ofReal_one, one_mul] at h5
    have h6 := Complex.neg_pi_lt_arg ω
    have h7 := Complex.arg_le_pi ω
    have hpi := Real.pi_pos
    have hper : ∀ x : ℝ, Complex.exp (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp (x * Complex.I) := fun x => by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rcases lt_or_gt_of_ne hθ0 with hθn | hθp
    · rcases le_or_gt (Complex.arg ω) 0 with h | h
      · exact ⟨_, h5.symm, div_nonneg_of_nonpos h hθn.le, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · refine ⟨Complex.arg ω - 2 * Real.pi, ?_, div_nonneg_of_nonpos (by linarith) hθn.le,
          abs_le.2 ⟨by linarith, by linarith⟩⟩
        rw [← hper, sub_add_cancel, h5]
    · rcases le_or_gt 0 (Complex.arg ω) with h | h
      · exact ⟨_, h5.symm, div_nonneg h hθp.le, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · refine ⟨Complex.arg ω + 2 * Real.pi, ?_, div_nonneg (by linarith) hθp.le,
          abs_le.2 ⟨by linarith, by linarith⟩⟩
        rw [hper, h5]
  set n := ⌊α / θ⌋₊ with hn
  have hθa : 0 < |θ| := abs_pos.2 hθ0
  refine ⟨k * n, Nat.mul_le_mul_left _ (Nat.floor_le_floor ?_), ?_⟩
  · rw [← abs_of_nonneg hα0, abs_div]; gcongr
  · have h5 : l ^ (k * n) = Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
      rw [pow_mul, ← ht, hte, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h5, hα]
    refine (exp_dist _ _).trans_lt (lt_of_le_of_lt ?_ hθc)
    have h6 := Nat.floor_le hα0
    have h7 := Nat.lt_floor_add_one (α / θ)
    have h8 : n * θ - α = θ * (n - α / θ) := by field_simp
    rw [h8, abs_mul]
    refine mul_le_of_le_one_right hθa.le (abs_le.2 ⟨by linarith, by linarith⟩)

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- An orbit in the interior of the filled Julia set whose steps are controlled by the distance to
the Julia set does not accumulate on the Julia set, when there are no parabolic cycles. -/
private lemma no_orbit_limit (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hNP : ¬ HasParabolicCycle P)
    {p : ℕ} (hp : 0 < p) {a : ℕ → ℂ} (hstep : ∀ k, a (k + 1) = (ev P)^[p] (a k))
    (haA : ∀ k, a k ∉ basinOfInfinity P) (haJ : ∀ k, a k ∉ juliaSet P) {C : ℝ} (hC0 : 0 ≤ C)
    (hlin : ∀ k, dist (a (k + 1)) (a k) ≤ C * infDist (a k) (juliaSet P))
    (hacc : ∀ κ : ℝ, 0 < κ → ∀ N, ∃ k ≥ N, infDist (a k) (juliaSet P) < κ) : False := by
  set g := (ev P)^[p] with hg
  have hgc : Continuous g := evn_continuous P p
  obtain ⟨R, hR1, hR⟩ := green_bdd hG 0
  have haR : ∀ k, ‖a k‖ ≤ R := fun k => hR _ ((hG.zero_iff _).2 (haA k)).le
  -- accumulation points on the Julia set are fixed
  have hfix : ∀ y ∈ juliaSet P, ∀ u : ℕ → ℕ, Tendsto (fun i => a (u i)) atTop (𝓝 y) → g y = y := by
    intro y hy u hu
    have h1 : Tendsto (fun i => dist (g (a (u i))) (a (u i))) atTop (𝓝 (dist (g y) y)) :=
      ((hgc.tendsto y).comp hu).dist hu
    have h2 : Tendsto (fun i => C * infDist (a (u i)) (juliaSet P)) atTop (𝓝 (C * 0)) := by
      have := ((continuous_infDist_pt (juliaSet P)).tendsto y).comp hu
      rw [infDist_zero_of_mem hy] at this
      exact this.const_mul C
    rw [mul_zero] at h2
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto' h1 h2 fun i => ?_)
    rw [← hstep]; exact hlin _
  choose u hu1 hu2 using fun i : ℕ => hacc (1 / ((i : ℝ) + 1)) (by positivity) i
  obtain ⟨y, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
    (fun i => mem_closedBall_zero_iff.2 (haR (u i)))
  set v : ℕ → ℕ := fun i => u (φ i) with hv
  have hvt : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun i => hu1 (φ i)) hφ.tendsto_atTop
  have hvlim : Tendsto (fun i => a (v i)) atTop (𝓝 y) := hlim
  have hy : y ∈ juliaSet P := by
    have h1 := ((continuous_infDist_pt (juliaSet P)).tendsto y).comp hvlim
    have h2 : infDist y (juliaSet P) ≤ 0 := le_of_tendsto_of_tendsto' h1
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun i => (hu2 (φ i)).le
    by_contra h
    exact absurd (infDist_julia_pos hP hG h) (not_lt.2 h2)
  have hgy : g y = y := hfix y hy v hvlim
  set l := deriv g y with hl
  have hd : HasDerivAt g l y := (evn_differentiable P p y).hasDerivAt
  have hroot : ∀ m : ℕ, 0 < m → l ^ m ≠ 1 := fun m hm h => hNP ⟨y, p, hp, hgy, m, hm, h⟩
  have hlinz : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ w, dist w y < ρ →
      ‖g w - y - l * (w - y)‖ ≤ ε * dist w y := by
    intro ε hε
    have h1 := (hasDerivAt_iff_isLittleO.1 hd).def hε
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ρ, hρ, fun w hw => ?_⟩
    have h3 := h2 hw
    rw [hgy, smul_eq_mul, mul_comm (w - y), ← dist_eq_norm w y] at h3
    exact h3
  -- no point of a neighbourhood of `y` can have only bounded orbits
  have hbad : ∀ ρ > 0, (∀ w ∈ ball y ρ, w ∉ basinOfInfinity P) → False := fun ρ hρ h => by
    obtain ⟨w, hw, hwA⟩ := exists_basin_near hG hy hρ
    exact h w hw hwA
  rcases lt_or_ge ‖l‖ 1 with hl1 | hl1
  · -- attracting
    obtain ⟨ρ, hρ, h1⟩ := hlinz (1 - ‖l‖) (by linarith)
    refine hbad ρ hρ fun w hw hwA => ?_
    have h2 : ∀ n, g^[n] w ∈ ball y ρ := by
      intro n
      induction n with
      | zero => exact hw
      | succ n ih =>
        rw [Function.iterate_succ_apply', mem_ball, dist_eq_norm]
        have h3 := h1 _ (mem_ball.1 ih)
        set z := g^[n] w
        have h4 : g z - y = (g z - y - l * (z - y)) + l * (z - y) := by ring
        rw [h4]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, ← dist_eq_norm z y]
        have h5 := mem_ball.1 ih
        nlinarith
    have h3 : Tendsto (fun n => ‖(ev P)^[p * n] w‖) atTop atTop :=
      (mem_basin.1 hwA).comp (tendsto_id.const_mul_atTop' hp)
    obtain ⟨n, hn⟩ := (h3.eventually_gt_atTop (‖y‖ + ρ)).exists
    have h4 := h2 n
    rw [hg, ← Function.iterate_mul, mem_ball, dist_eq_norm] at h4
    linarith [norm_sub_norm_le ((ev P)^[p * n] w) y]
  rcases hl1.lt_or_eq with hl2 | hl2
  · -- repelling
    set ν := (1 + ‖l‖) / 2 with hν
    have hν1 : 1 < ν := by rw [hν]; linarith
    obtain ⟨ρ, hρ, h1⟩ := hlinz ((‖l‖ - 1) / 2) (by linarith)
    have hexpand : ∀ w, dist w y < ρ → ν * dist w y ≤ dist (g w) y := by
      intro w hw
      have h2 := h1 w hw
      have h3 : l * (w - y) = (g w - y) - (g w - y - l * (w - y)) := by ring
      have h4 := norm_sub_le (g w - y) (g w - y - l * (w - y))
      rw [← h3, norm_mul, ← dist_eq_norm, ← dist_eq_norm] at h4
      rw [hν]; linarith
    -- predecessors of points close to `y` are close to `y`
    obtain ⟨ρ', hρ', hρ'ρ, N, hN⟩ : ∃ ρ' > 0, ρ' ≤ ρ ∧ ∃ N, ∀ k ≥ N, dist (a (k + 1)) y < ρ' →
        dist (a k) y < ρ := by
      by_contra hcon
      push Not at hcon
      choose w hw1 hw2 hw3 using fun i : ℕ => hcon (min ρ (1 / ((i : ℝ) + 1))) (by positivity)
        (min_le_left _ _) i
      obtain ⟨y₂, -, ψ, hψ, hlim2⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
        (fun i => mem_closedBall_zero_iff.2 (haR (w i)))
      have h2 : g y₂ = y := by
        have h3 := ((hgc.tendsto y₂).comp hlim2).dist (tendsto_const_nhds (x := y))
        refine dist_le_zero.1 (le_of_tendsto_of_tendsto' h3
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop) fun i => ?_)
        simp only [Function.comp]
        rw [← hstep]
        exact (hw2 (ψ i)).le.trans (min_le_right _ _)
      have h3 : y₂ ∈ juliaSet P := (julia_evn_iff hP hG p y₂).1 (by rw [← hg, h2]; exact hy)
      have h4 := hfix y₂ h3 (fun i => w (ψ i)) hlim2
      have h5 : y₂ = y := h4.symm.trans h2
      have h6 := hlim2.dist (tendsto_const_nhds (x := y))
      rw [h5, dist_self] at h6
      exact absurd (ge_of_tendsto' h6 fun i => hw3 (ψ i)) (not_le.2 hρ)
    have hback : ∀ j k, N ≤ k → dist (a (k + j)) y < ρ' → ν ^ j * dist (a k) y < ρ' := by
      intro j
      induction j with
      | zero => intro k _ h; simpa using h
      | succ j ih =>
        intro k hk h
        have h2 := ih (k + 1) (by omega) (by rwa [show k + 1 + j = k + (j + 1) by omega])
        have h3 : dist (a (k + 1)) y < ρ' := by
          refine lt_of_le_of_lt ?_ h2
          exact le_mul_of_one_le_left dist_nonneg (one_le_pow₀ hν1.le)
        have h4 := hexpand _ (hN k hk h3)
        rw [← hstep] at h4
        calc ν ^ (j + 1) * dist (a k) y = ν ^ j * (ν * dist (a k) y) := by ring
          _ ≤ ν ^ j * dist (a (k + 1)) y := by gcongr
          _ < ρ' := h2
    have hne : 0 < dist (a N) y := dist_pos.2 fun h => haJ N (h ▸ hy)
    obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (ρ' / dist (a N) y) hν1
    rw [div_lt_iff₀ hne] at hj₀
    obtain ⟨i, hi1, hi2⟩ := ((hvlim.eventually (ball_mem_nhds y hρ')).and
      (hvt.eventually_ge_atTop (N + j₀))).exists
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show N ≤ v i by omega)
    have h2 := hback j N le_rfl (by rw [← hj]; exact hi1)
    have h3 : ν ^ j₀ ≤ ν ^ j := pow_le_pow_right₀ hν1.le (by omega)
    have h4 : ν ^ j₀ * dist (a N) y ≤ ν ^ j * dist (a N) y := by gcongr
    linarith
  · -- irrationally indifferent
    have hl1' : ‖l‖ = 1 := hl2.symm
    have hl0 : 0 < ‖l - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (by simpa using hroot 1 one_pos))
    set c := min (1 / 2) (‖l - 1‖ / (2 * (C + 1))) with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 / 2 := min_le_left _ _
    obtain ⟨ρ, hρ, h1⟩ := hlinz (‖l - 1‖ / 2) (by positivity)
    have hfat : ∀ k, dist (a k) y < ρ → c * dist (a k) y ≤ infDist (a k) (juliaSet P) := by
      intro k hk
      have h2 := h1 _ hk
      have h3 := hlin k
      rw [hstep, dist_eq_norm] at h3
      have h4 : (l - 1) * (a k - y) = (g (a k) - a k) - (g (a k) - y - l * (a k - y)) := by ring
      have h5 := norm_sub_le (g (a k) - a k) (g (a k) - y - l * (a k - y))
      rw [← h4, norm_mul, ← dist_eq_norm (a k) y] at h5
      have h6 : ‖l - 1‖ / 2 * dist (a k) y ≤ (C + 1) * infDist (a k) (juliaSet P) := by
        have := infDist_nonneg (x := a k) (s := juliaSet P)
        linarith
      have h7 : c ≤ ‖l - 1‖ / (2 * (C + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h7
      have h8 : (C + 1) * (c * dist (a k) y) ≤ (C + 1) * infDist (a k) (juliaSet P) := by
        refine le_trans ?_ h6
        have := dist_nonneg (x := a k) (y := y)
        nlinarith
      exact le_of_mul_le_mul_left h8 (by linarith)
    obtain ⟨M, hM⟩ := dense_powers hl1' hroot (show 0 < c / 4 by positivity)
    -- uniform linearisation of the first iterates
    obtain ⟨ρ', hρ', h2⟩ : ∃ ρ' > 0, ∀ m ≤ M, ∀ w, dist w y < ρ' →
        ‖g^[m] w - y - l ^ m * (w - y)‖ ≤ c / 4 * dist w y := by
      have key : ∀ m, ∀ᶠ w in 𝓝 y, ‖g^[m] w - y - l ^ m * (w - y)‖ ≤ c / 4 * dist w y := by
        intro m
        have h3 := (hasDerivAt_iff_isLittleO.1 (hd.iterate y hgy m)).def
          (show 0 < c / 4 by positivity)
        filter_upwards [h3] with w hw
        rw [Function.iterate_fixed hgy m, smul_eq_mul, mul_comm (w - y), ← dist_eq_norm w y] at hw
        exact hw
      have h3 : ∀ᶠ w in 𝓝 y, ∀ m ∈ Finset.range (M + 1),
          ‖g^[m] w - y - l ^ m * (w - y)‖ ≤ c / 4 * dist w y :=
        (Filter.eventually_all_finset _).2 fun m _ => key m
      obtain ⟨ρ', hρ', h4⟩ := Metric.eventually_nhds_iff.1 h3
      exact ⟨ρ', hρ', fun m hm w hw => h4 hw m (Finset.mem_range.2 (by omega))⟩
    obtain ⟨i, hi⟩ := (hvlim.eventually (ball_mem_nhds y (show 0 < min ρ' (ρ / 2) by
      positivity))).exists
    set k := v i with hk
    set s := dist (a k) y with hs
    have hs1 : s < ρ' := (mem_ball.1 hi).trans_le (min_le_left _ _)
    have hs2 : s < ρ / 2 := (mem_ball.1 hi).trans_le (min_le_right _ _)
    have hs0 : 0 < s := dist_pos.2 fun h => haJ k (h ▸ hy)
    have hiter : ∀ m, a (k + m) = g^[m] (a k) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [← add_assoc, hstep, ih, Function.iterate_succ_apply']
    have hu0 : a k - y ≠ 0 := by rw [← norm_pos_iff, ← dist_eq_norm]; exact hs0
    have hsphere : ∀ w, dist w y = s → G w = 0 := by
      intro w hw
      obtain ⟨m, hm, hmω⟩ := hM ((w - y) / (a k - y)) (by
        rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, hw, div_self hs0.ne'])
      have h3 := h2 m hm (a k) hs1
      rw [← hiter] at h3
      have h4 : ‖l ^ m * (a k - y) - (w - y)‖ ≤ c / 4 * s := by
        have h5 : l ^ m * (a k - y) - (w - y) = (l ^ m - (w - y) / (a k - y)) * (a k - y) := by
          field_simp
        rw [h5, norm_mul, ← dist_eq_norm (a k) y]
        gcongr
      have h5 : dist w (a (k + m)) ≤ c / 2 * s := by
        rw [dist_comm, dist_eq_norm]
        have h6 : a (k + m) - w = (a (k + m) - y - l ^ m * (a k - y)) +
            (l ^ m * (a k - y) - (w - y)) := by ring
        rw [h6]
        exact (norm_add_le _ _).trans (by linarith)
      have h6 : dist (a (k + m)) y ≤ s + c / 2 * s := by
        have := dist_triangle_left (a (k + m)) y w
        rw [hw] at this
        linarith
      have h7 : s - c / 2 * s ≤ dist (a (k + m)) y := by
        have := dist_triangle w (a (k + m)) y
        rw [hw] at this
        linarith
      have h8 := hfat (k + m) (by nlinarith)
      have h9 : dist w (a (k + m)) < infDist (a (k + m)) (juliaSet P) := by
        refine lt_of_lt_of_le (lt_of_le_of_lt h5 ?_) h8
        have h10 : c * (s - c / 2 * s) ≤ c * dist (a (k + m)) y := by gcongr
        have h11 : c * (c * s) ≤ 1 / 2 * (c * s) := by gcongr
        have h12 : 0 < c * s := by positivity
        linarith
      rw [hG.zero_iff]
      intro hwA
      exact haA (k + m) (subset_basin_of_connected hG (convex_ball _ _).isPreconnected
        (fun u hu => ball_disjoint_julia le_rfl hu) h9 hwA
        (mem_ball_self (dist_nonneg.trans_lt h9)))
    refine hbad s hs0 fun w hw hwA => ?_
    obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall y s).exists_isMaxOn
      ⟨w, ball_subset_closedBall hw⟩ hG.cont.continuousOn
    have hz0 : 0 < G z := ((hG.pos_iff w).2 hwA).trans_le (hmax (ball_subset_closedBall hw))
    have hzs : z ∈ ball y s := by
      rw [mem_ball]
      refine lt_of_le_of_ne hz fun h => ?_
      rw [hsphere z h] at hz0; exact lt_irrefl _ hz0
    refine no_localMax hP hG ((hG.pos_iff z).1 hz0) ?_
    filter_upwards [isOpen_ball.mem_nhds hzs] with w hw using hmax (ball_subset_closedBall hw)

end

/-! ### Critical orbits in periodic components -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- For a polynomial with no parabolic cycles, an orbit in the interior of the filled Julia set
that returns to a component of the complement of the Julia set does not accumulate on the Julia
set. -/
private lemma periodic_away (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hNP : ¬ HasParabolicCycle P)
    {c : ℂ} (hcA : c ∉ basinOfInfinity P) (hcJ : c ∉ juliaSet P)
    (hacc : ∀ κ : ℝ, 0 < κ → ∃ l, infDist ((ev P)^[l] c) (juliaSet P) < κ) {i j : ℕ} (hij : i < j)
    (hc : (ev P)^[j] c ∈ connectedComponentIn (juliaSet P)ᶜ ((ev P)^[i] c)) : False := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + i := ⟨j - i, by omega⟩
  have hp : 0 < p := by omega
  have hnA : ∀ n, (ev P)^[n] c ∉ basinOfInfinity P := fun n h => hcA ((basin_evn_iff hP hG n c).1 h)
  have hnJ : ∀ n, (ev P)^[n] c ∉ juliaSet P := fun n h => hcJ ((julia_evn_iff hP hG n c).1 h)
  have hpos : ∀ n, 0 < infDist ((ev P)^[n] c) (juliaSet P) := fun n =>
    infDist_julia_pos hP hG (hnJ n)
  set b := (ev P)^[i] c with hb
  set U := connectedComponentIn (juliaSet P)ᶜ b with hU
  have hbU : b ∈ U := mem_connectedComponentIn (hnJ i)
  have hUo : IsOpen U := isClosed_julia.isOpen_compl.connectedComponentIn
  have hUJ : ∀ w ∈ U, w ∉ juliaSet P := fun w hw => connectedComponentIn_subset _ _ hw
  have hUA : ∀ w ∈ U, w ∉ basinOfInfinity P := fun w hw hwA =>
    hnA i (subset_basin_of_connected hG isPreconnected_connectedComponentIn hUJ hw hwA hbU)
  obtain ⟨C, hC0, hC⟩ := orbit_linear hP hG hUo isPreconnected_connectedComponentIn hUA hUJ hbU hc
  set a : ℕ → ℂ := fun k => (ev P)^[p * k] b with ha
  have haeq : ∀ k, a k = (ev P)^[p * k + i] c := fun k => by
    simp only [ha, hb]; rw [← Function.iterate_add_apply]
  refine no_orbit_limit hP hG hNP hp (a := a) (fun k => ?_) (fun k => by rw [haeq]; exact hnA _)
    (fun k => by rw [haeq]; exact hnJ _) hC0 (fun k => ?_) ?_
  · simp only [ha]; rw [show p * (k + 1) = p + p * k by ring, Function.iterate_add_apply]
  · have h1 := hC (p * k)
    have h2 : a (k + 1) = (ev P)^[p * k] ((ev P)^[p + i] c) := by
      rw [haeq, show p * (k + 1) + i = p * k + (p + i) by ring, Function.iterate_add_apply]
    rw [h2]; exact h1
  · -- the subsequence also accumulates
    intro κ hκ N
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ s ≤ p, ∀ w, ‖w‖ ≤ (Classical.choose (green_bdd hG 0)) →
        infDist w (juliaSet P) < δ → infDist ((ev P)^[s] w) (juliaSet P) < κ := by
      by_contra hcon
      push Not at hcon
      choose s hs w hw hw1 hw2 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨y, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) _).tendsto_subseq
        (fun n => mem_closedBall_zero_iff.2 (hw n))
      have h1 : infDist y (juliaSet P) ≤ 0 := le_of_tendsto_of_tendsto'
        (((continuous_infDist_pt (juliaSet P)).tendsto y).comp hlim)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun n => (hw1 (φ n)).le
      have hy : y ∈ juliaSet P := by
        by_contra h
        exact absurd (infDist_julia_pos hP hG h) (not_lt.2 h1)
      have h2 : ∀ s, ∀ᶠ n in atTop, infDist ((ev P)^[s] (w (φ n))) (juliaSet P) < κ := by
        intro s
        have h3 := ((continuous_infDist_pt (juliaSet P)).tendsto _).comp
          (((evn_continuous P s).tendsto y).comp hlim)
        rw [infDist_zero_of_mem ((julia_evn_iff hP hG s y).2 hy)] at h3
        exact h3.eventually (gt_mem_nhds hκ)
      have h3 : ∀ᶠ n in atTop, ∀ s ∈ Finset.range (p + 1),
          infDist ((ev P)^[s] (w (φ n))) (juliaSet P) < κ :=
        (Filter.eventually_all_finset _).2 fun s _ => h2 s
      obtain ⟨n, hn⟩ := h3.exists
      exact absurd (hn _ (Finset.mem_range.2 (Nat.lt_succ_of_le (hs (φ n))))) (not_lt.2 (hw2 (φ n)))
    have hRb := (Classical.choose_spec (green_bdd hG 0)).2
    -- a small value at a late time
    obtain ⟨κ', hκ', hκ'2⟩ : ∃ κ' : ℝ, 0 < κ' ∧ ∀ l ≤ p * N + i,
        κ' ≤ infDist ((ev P)^[l] c) (juliaSet P) := by
      obtain ⟨l, -, hmin⟩ := (Finset.range (p * N + i + 1)).exists_min_image
        (fun l => infDist ((ev P)^[l] c) (juliaSet P)) ⟨0, by simp⟩
      exact ⟨_, hpos l, fun l' hl' => hmin l' (Finset.mem_range.2 (by omega))⟩
    obtain ⟨l, hl⟩ := hacc (min δ κ') (by positivity)
    have hlN : p * N + i < l := by
      by_contra h
      exact absurd (hκ'2 l (not_lt.1 h)) (not_le.2 (hl.trans_le (min_le_right _ _)))
    -- move forward to a time in the progression
    set t := l - i with ht
    refine ⟨t / p + 1, ?_, ?_⟩
    · have h1 : N ≤ t / p := (Nat.le_div_iff_mul_le hp).2 (by rw [mul_comm]; omega)
      omega
    · have h1 := Nat.div_add_mod t p
      have h2 := Nat.mod_lt t hp
      have h3 := hδ' (p - t % p) (by omega) ((ev P)^[l] c)
        (hRb _ ((hG.zero_iff _).2 (hnA l)).le) (hl.trans_le (min_le_left _ _))
      have h5 : a (t / p + 1) = (ev P)^[p - t % p] ((ev P)^[l] c) := by
        have h6 : p * (t / p + 1) = p * (t / p) + p := by ring
        rw [haeq, show p * (t / p + 1) + i = p - t % p + l by omega, Function.iterate_add_apply]
      rw [h5]; exact h3

end

/-! ### Critical points outside the Julia set -/

section

variable {P : Polynomial ℂ} {G : ℂ → ℝ}

/-- A critical point outside the Julia set whose orbit comes arbitrarily close to it. -/
private def Bad (P : Polynomial ℂ) (c : ℂ) : Prop :=
  P.derivative.eval c = 0 ∧ c ∉ juliaSet P ∧
    ∀ κ : ℝ, 0 < κ → ∃ l, infDist ((ev P)^[l] c) (juliaSet P) < κ

private lemma exists_pos_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i ∈ s, κ ≤ f i := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨i, hi, hmin⟩ := s.exists_min_image f h
    exact ⟨f i, hf i hi, hmin⟩

private lemma Bad.notMem_basin (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {c : ℂ} (h : Bad P c) :
    c ∉ basinOfInfinity P := by
  intro hcA
  obtain ⟨R, hR⟩ := (isCompact_julia hG).isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := ((mem_basin.1 hcA).eventually_ge_atTop (R + 1)).exists_forall_of_atTop
  obtain ⟨κ, hκ, hκ'⟩ := exists_pos_lower (Finset.range N)
    (fun l => infDist ((ev P)^[l] c) (juliaSet P)) fun l _ =>
      infDist_julia_pos hP hG fun h' => h.2.1 ((julia_evn_iff hP hG l c).1 h')
  obtain ⟨l, hl⟩ := h.2.2 (min κ 1) (by positivity)
  rcases lt_or_ge l N with hlN | hlN
  · exact absurd (hκ' l (Finset.mem_range.2 hlN)) (not_le.2 (hl.trans_le (min_le_left _ _)))
  · obtain ⟨y, hy, hyd⟩ := (isCompact_julia hG).exists_infDist_eq_dist (nonempty_julia hP hG)
      ((ev P)^[l] c)
    have h1 := hN l hlN
    have h2 := hR y hy
    have h3 := norm_sub_norm_le ((ev P)^[l] c) y
    rw [← dist_eq_norm, ← hyd] at h3
    linarith [hl.trans_le (min_le_right κ 1)]

/-- Eventually the components visited by a bad critical orbit contain no critical point. -/
private lemma Bad.eventually_free (hP : 2 ≤ P.natDegree) (hG : IsGreen P G)
    (hNP : ¬ HasParabolicCycle P)
    {c : ℂ} (h : Bad P c) : ∃ K : ℕ, ∀ j ≥ K,
      ∀ w ∈ connectedComponentIn (juliaSet P)ᶜ ((ev P)^[j] c), P.derivative.eval w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  choose j hj w hw hw0 using hcon
  have hinf : (range j).Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have h1 := hB (mem_range_self (B + 1))
    have h2 := hj (B + 1)
    omega
  -- a critical point in each visited component
  have hex : ∀ n ∈ range j, ∃ w ∈ connectedComponentIn (juliaSet P)ᶜ ((ev P)^[n] c),
      P.derivative.eval w = 0 := by
    rintro _ ⟨k, rfl⟩; exact ⟨w k, hw k, hw0 k⟩
  choose! f hf hf0 using hex
  obtain ⟨m, hm, n, hn, hmn, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (t := (critSet P : Set ℂ)) (f := f) (fun n hn => (mem_critSet hP).2 (hf0 n hn))
    (critSet P).finite_toSet
  wlog hlt : m < n generalizing m n
  · exact this n hn m hm hmn.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
  have hnJ : (ev P)^[n] c ∉ juliaSet P := fun h' => h.2.1 ((julia_evn_iff hP hG n c).1 h')
  refine periodic_away hP hG hNP (h.notMem_basin hP hG) h.2.1 h.2.2 hlt ?_
  have h1 := connectedComponentIn_eq (hf m hm)
  have h2 := connectedComponentIn_eq (hf n hn)
  rw [h1, heq, ← h2]
  exact mem_connectedComponentIn hnJ

/-- Times at which the bad critical orbits come closest to the Julia set so far. -/
private lemma exists_record (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) {c₀ : ℂ} (h₀ : Bad P c₀)
    (N : ℕ)
    {κ : ℝ} (hκ : 0 < κ) : ∃ k ≥ N, ∃ c, Bad P c ∧ infDist ((ev P)^[k] c) (juliaSet P) < κ ∧
      ∀ l ≤ k, ∀ c', Bad P c' →
        infDist ((ev P)^[k] c) (juliaSet P) ≤ infDist ((ev P)^[l] c') (juliaSet P) := by
  classical
  have hpos : ∀ c, Bad P c → ∀ l, 0 < infDist ((ev P)^[l] c) (juliaSet P) := fun c hc l =>
    infDist_julia_pos hP hG fun h' => hc.2.1 ((julia_evn_iff hP hG l c).1 h')
  set B := (critSet P).filter (Bad P) with hB
  have hmemB : ∀ c, Bad P c → c ∈ B := fun c hc =>
    Finset.mem_filter.2 ⟨(mem_critSet hP).2 hc.1, hc⟩
  obtain ⟨μ, hμ, hμ'⟩ := exists_pos_lower (B ×ˢ Finset.range N)
    (fun q => infDist ((ev P)^[q.2] q.1) (juliaSet P)) fun q hq =>
      hpos _ (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2 _
  have hex : ∃ k, ∃ c, Bad P c ∧ infDist ((ev P)^[k] c) (juliaSet P) < min μ κ := by
    obtain ⟨l, hl⟩ := h₀.2.2 (min μ κ) (by positivity)
    exact ⟨l, c₀, h₀, hl⟩
  set k := Nat.find hex with hk
  obtain ⟨c₁, hc₁, hc₁'⟩ := Nat.find_spec hex
  obtain ⟨c, hc, hmin⟩ := B.exists_min_image
    (fun c => infDist ((ev P)^[k] c) (juliaSet P)) ⟨c₁, hmemB c₁ hc₁⟩
  have hcB := (Finset.mem_filter.1 hc).2
  have hlt : infDist ((ev P)^[k] c) (juliaSet P) < min μ κ :=
    (hmin c₁ (hmemB c₁ hc₁)).trans_lt hc₁'
  refine ⟨k, ?_, c, hcB, hlt.trans_le (min_le_right _ _), fun l hl c' hc' => ?_⟩
  · by_contra h
    exact absurd (hμ' (c, k) (Finset.mem_product.2 ⟨hc, Finset.mem_range.2 (not_le.1 h)⟩))
      (not_le.2 (hlt.trans_le (min_le_left _ _)))
  · rcases hl.lt_or_eq with h | rfl
    · have h1 := Nat.find_min hex h
      push Not at h1
      exact hlt.le.trans (h1 c' hc')
    · exact hmin c' (hmemB c' hc')

/-- There are no bad critical points in the absence of parabolic cycles and of recurrent critical
points in the Julia set. -/
private lemma not_bad (hP : 2 ≤ P.natDegree) (hG : IsGreen P G) (hNP : ¬ HasParabolicCycle P)
    (hN : CriticalPointsInJuliaNonrecurrent P) (c₀ : ℂ) : ¬ Bad P c₀ := by
  classical
  intro h₀
  have hpos : ∀ c, Bad P c → ∀ l, 0 < infDist ((ev P)^[l] c) (juliaSet P) := fun c hc l =>
    infDist_julia_pos hP hG fun h' => hc.2.1 ((julia_evn_iff hP hG l c).1 h')
  -- the other critical points outside the Julia set
  have hgood : ∀ c, ∃ κ : ℝ, 0 < κ ∧ (P.derivative.eval c = 0 → c ∉ juliaSet P → ¬ Bad P c →
      ∀ l, κ ≤ infDist ((ev P)^[l] c) (juliaSet P)) := by
    intro c
    by_cases h : P.derivative.eval c = 0 ∧ c ∉ juliaSet P ∧ ¬ Bad P c
    · obtain ⟨h1, h2, h3⟩ := h
      rw [Bad] at h3
      push Not at h3
      obtain ⟨κ, hκ, h4⟩ := h3 h1 h2
      exact ⟨κ, hκ, fun _ _ _ => h4⟩
    · exact ⟨1, one_pos, fun a b d => absurd ⟨a, b, d⟩ h⟩
  choose κg hκg hκg' using hgood
  obtain ⟨κ₀, hκ₀, hκ₀'⟩ := exists_pos_lower (critSet P) κg fun c _ => hκg c
  -- a uniform time after which visited components are free of critical points
  have hfree : ∀ c, ∃ K : ℕ, Bad P c → ∀ j ≥ K,
      ∀ w ∈ connectedComponentIn (juliaSet P)ᶜ ((ev P)^[j] c), P.derivative.eval w ≠ 0 := by
    intro c
    by_cases h : Bad P c
    · obtain ⟨K, hK⟩ := h.eventually_free hP hG hNP
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Kf hKf using hfree
  set K₀ := (critSet P).sup Kf with hK₀
  have hK₀' : ∀ c, Bad P c → ∀ j ≥ K₀,
      ∀ w ∈ connectedComponentIn (juliaSet P)ᶜ ((ev P)^[j] c), P.derivative.eval w ≠ 0 :=
    fun c hc j hj => hKf c hc j ((Finset.le_sup (f := Kf) ((mem_critSet hP).2 hc.1)).trans hj)
  obtain ⟨κ₁, hκ₁, hκ₁'⟩ := exists_pos_lower ((critSet P).filter (Bad P))
    (fun c => infDist ((ev P)^[K₀] c) (juliaSet P)) fun c hc => hpos c (Finset.mem_filter.1 hc).2 _
  -- the constants of the pullback estimates
  obtain ⟨r₀, hr₀, hr₀1, hctl⟩ := pullback_control hP hG hN
  obtain ⟨C, hC1, hC⟩ := near_piece hP hG (critSet P).card
  obtain ⟨D, hD1, hD⟩ := chart_distortion (τ := 7 / 8) (by norm_num)
  have hC0 : 0 < C := by linarith
  have hD0 : 0 < D := by linarith
  set η := κ₁ / (2 * (D * C + C)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨M, hM⟩ := inradius_small hP hG hη0
  obtain ⟨k, hk, c, hc, hδκ, hrec⟩ := exists_record hP hG h₀ (K₀ + M)
    (show 0 < min κ₀ (2 * r₀) by positivity)
  set p := (ev P)^[k] c with hp
  set δ := infDist p (juliaSet P) with hδ
  have hδ0 : 0 < δ := hpos c hc k
  have hδ1 : δ < κ₀ := hδκ.trans_le (min_le_left _ _)
  have hδ2 : δ < 2 * r₀ := hδκ.trans_le (min_le_right _ _)
  have haway : Away P (δ / 2) k := by
    intro c' hc' hc'J l hl
    rw [mul_div_cancel₀ _ two_ne_zero]
    by_cases hb : Bad P c'
    · exact hrec l hl c' hb
    · exact hδ1.le.trans ((hκ₀' c' ((mem_critSet hP).2 hc')).trans (hκg' c' hc' hc'J hb l))
  have hctl' := hctl (δ / 2) (by positivity) (by linarith) k haway
  obtain ⟨m, rfl⟩ : ∃ m, k = m + K₀ := ⟨k - K₀, by omega⟩
  set v := (ev P)^[K₀] c with hv
  have hvp : (ev P)^[m] v = p := by rw [hv, hp, Function.iterate_add_apply]
  obtain ⟨φ, hφ, hφf⟩ := chart_affine hP hδ0 m v (by
    intro l i hli hl w hw
    have h1 : W P l ((ev P)^[i] v) δ ⊆ connectedComponentIn (juliaSet P)ᶜ ((ev P)^[i] v) := by
      refine (isPreconnected_W _ _ _).subset_connectedComponentIn (mem_W _ _ hδ0) fun u hu huJ => ?_
      have h2 := W_maps hu
      rw [← Function.iterate_add_apply, hli, hvp] at h2
      exact ball_disjoint_julia (hδ ▸ le_rfl) h2 ((julia_evn_iff hP hG l u).2 huJ)
    have h2 := h1 hw
    rw [hv, ← Function.iterate_add_apply] at h2
    exact hK₀' c hc (i + K₀) (Nat.le_add_left _ _) w h2)
  rw [hvp] at hφf
  have hVc := W_compl_nonempty hP hG m v δ
  set V := W P m v δ with hV
  obtain ⟨y, hy, hpy⟩ := (isCompact_julia hG).exists_infDist_eq_dist (nonempty_julia hP hG) p
  rw [← hδ] at hpy
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
  set ζ : ℂ := (7 / 8 : ℝ) * ((y - p) / δ) with hζ
  have hyp1 : ‖(y - p) / (δ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0, ← dist_eq_norm,
      dist_comm, ← hpy, div_self hδ0.ne']
  have hζn : ‖ζ‖ = 7 / 8 := by
    rw [hζ, norm_mul, hyp1, Complex.norm_real, mul_one]; norm_num
  have hζf : (ev P)^[m] (φ ζ) = p + (7 / 8 : ℝ) * (y - p) := by
    rw [hφf ζ (by rw [hζn]; norm_num), hζ]
    field_simp
  have hdist : dist ((ev P)^[m] (φ ζ)) y < δ / 2 / 2 := by
    have h0 : p + ((7 / 8 : ℝ) : ℂ) * (y - p) - y = ((1 / 8 : ℝ) : ℂ) * (p - y) := by
      push_cast; ring
    rw [hζf, dist_eq_norm, h0, norm_mul, ← dist_eq_norm, ← hpy, Complex.norm_real]
    norm_num; linarith
  obtain ⟨x, hxJ, hxy, h⟩ := hC (δ / 2) (by positivity) m (hctl' m (Nat.le_add_right _ _)) η
    (fun x hx => hM m (by omega) x hx _ (by linarith)) (φ ζ) y hy hdist
  have h1 := h {φ ζ} isPreconnected_singleton rfl (fun w hw => by rw [hw]; exact hdist) _ rfl
  have hxV : x ∈ Vᶜ := by
    intro hx
    have := W_maps hx
    rw [hxy, hvp, dist_comm, ← hpy] at this
    exact lt_irrefl _ this
  have h2 : infDist (φ ζ) Vᶜ ≤ C * η := (infDist_le_dist_of_mem hxV).trans h1
  have h3 := hD φ V v hφ hVc ζ 0 hζn.le (by norm_num)
  rw [hφ.zero] at h3
  have h4 : dist v x ≤ (D * C + C) * η := by
    have h5 := dist_triangle v (φ ζ) x
    have h6 : D * infDist (φ ζ) Vᶜ ≤ D * (C * η) := by gcongr
    linarith
  have h5 : (D * C + C) * η = κ₁ / 2 := by rw [hη]; field_simp
  have h6 := hκ₁' c (Finset.mem_filter.2 ⟨(mem_critSet hP).2 hc.1, hc⟩)
  have h7 := infDist_le_dist_of_mem (x := v) hxJ
  linarith

private theorem doubling_of_semihyperbolic (hP : 2 ≤ P.natDegree) (hG : IsGreen P G)
    (hNP : ¬ HasParabolicCycle P) (hN : CriticalPointsInJuliaNonrecurrent P) : Doubling P G := by
  have h1 : ∀ c, ∃ κ : ℝ, 0 < κ ∧ (P.derivative.eval c = 0 → c ∉ juliaSet P →
      ∀ l, κ ≤ infDist ((ev P)^[l] c) (juliaSet P)) := by
    intro c
    have h := not_bad hP hG hNP hN c
    rw [Bad] at h
    push Not at h
    by_cases h' : P.derivative.eval c = 0 ∧ c ∉ juliaSet P
    · obtain ⟨κ, hκ, h2⟩ := h h'.1 h'.2
      exact ⟨κ, hκ, fun _ _ => h2⟩
    · exact ⟨1, one_pos, fun a b => absurd ⟨a, b⟩ h'⟩
  choose κ hκ hκ' using h1
  obtain ⟨κ₀, hκ₀, hκ₀'⟩ := exists_pos_lower (critSet P) κ fun c _ => hκ c
  obtain ⟨r₀, hr₀, hr₀1, hctl⟩ := pullback_control hP hG hN
  refine doubling_of_control hP hG (r := min r₀ (κ₀ / 2)) (by positivity)
    ((min_le_left _ _).trans hr₀1) (q := (critSet P).card) fun m x hx => ?_
  refine hctl _ (by positivity) (min_le_left _ _) m (fun c hc hcJ l _ => ?_) m le_rfl x hx
  have h2 := hκ' c hc hcJ l
  have h3 := hκ₀' c ((mem_critSet hP).2 hc)
  linarith [min_le_right r₀ (κ₀ / 2)]

end

/-! ### The equivalence -/

private theorem semihyperbolic_of_john {P : Polynomial ℂ} (hP : 2 ≤ P.natDegree)
    (h : IsJohnDomainAtInfinity (basinOfInfinity P)) :
    ¬ HasParabolicCycle P ∧ CriticalPointsInJuliaNonrecurrent P := by
  obtain ⟨G, hG⟩ := exists_green hP
  have hD := doubling_of_john hP hG h
  exact ⟨no_parabolic_of_doubling hP hG hD, nonrecurrent_of_doubling hP hG hD⟩

private theorem john_of_semihyperbolic {P : Polynomial ℂ} (hP : 2 ≤ P.natDegree)
    (h : ¬ HasParabolicCycle P ∧ CriticalPointsInJuliaNonrecurrent P) :
    IsJohnDomainAtInfinity (basinOfInfinity P) := by
  obtain ⟨G, hG⟩ := exists_green hP
  exact john_of_doubling hP hG (doubling_of_semihyperbolic hP hG h.1 h.2)

end Helpers

/--
Resolved true: Carleson, Jones and Yoccoz proved that for every polynomial of degree at least `2`
the basin of infinity is a John domain if and only if the polynomial has no parabolic periodic
points and no critical point in the Julia set is recurrent (semi-hyperbolicity), extending the
real-quadratic equivalence to all complex polynomials once parabolic points are excluded. Source: L.
Carleson, Geometry of Julia sets, in B. Bielefeld and M. Lyubich (eds.), Problems in holomorphic
dynamics (Stony Brook, 1992), arXiv:math/9205209; Stony Brook - Open Problems in Dynamical Systems,
1992, Carleson 4, https://www.math.stonybrook.edu/open-problems-dynamical-systems; resolution: L.
Carleson, P. W. Jones and J.-C. Yoccoz, Julia and John, Bol. Soc. Bras. Mat. 25 (1994), 1-30, main
theorem ([CJY94, Theorem 1.1] in P. Lin, Quasisymmetry of semihyperbolic Julia equivalences,
preprint 2018, Theorem 1.3), as summarized in zbMATH Zbl 0804.30023 (review by N. Steinmetz): for a
polynomial P of degree ≥ 2 with Julia set J and basin at infinity A_∞ (J = ∂A_∞), each of the
following is equivalent to semi-hyperbolicity: (a) A_∞ is a John domain; ... (d) P has no parabolic
periodic points, and for all c ∈ J with P'(c) = 0, c ∉ ω(c) = closure ∪_{n≥1} P^n(c); N. Mihalache,
Julia and John revisited, Fund. Math. 215 (2011), 67-86, Section 1: the main result of Carleson,
Jones and Yoccoz 'states equivalence for polynomial maps between a geometric condition, John
regularity of the basin of infinity, and a topological condition on critical orbits,
semi-hyperbolicity', https://doi.org/10.1007/BF01232933.
-/
public theorem basinJohnIffSemiHyperbolic_holds : basinJohnIffSemiHyperbolic := fun _ hP =>
  ⟨semihyperbolic_of_john hP, john_of_semihyperbolic hP⟩

end MathlibExt.Dynamics.BasinOfInfinityJohnDomainAMR52Problem0025Wanted
