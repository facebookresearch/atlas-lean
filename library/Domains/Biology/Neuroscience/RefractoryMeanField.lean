/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.WilsonCowanMoments
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refractory mean-field neural populations

The active and refractory fractions evolve on a product of triangles. The Wilson–Cowan
reduction recovers exactly the equilibria, but the refractory nullcline is not invariant.

## References

* [V. Painchaud, N. Doyon and P. Desrosiers, *Beyond Wilson–Cowan dynamics: oscillations and
  chaos without inhibition* (Eqs. (4)–(11), Propositions 1–2 and corollary to Proposition 2)
  (not read; unverified)][painchaud2022beyond].
-/

@[expose] public noncomputable section

namespace Domains.Biology.Neuroscience.RefractoryMeanField

open Set Filter
open scoped Topology
open WantedExt.Biology.WilsonCowanStabilityWanted (input)

/-- Parameters for `n` populations. Each population has positive size, nonnegative activation
scale `α`, positive deactivation and recovery rates `β, γ`, and a nonnegative nondecreasing
response `F`. The drive `Q` and weights `W` are real and time independent. -/
structure Model (n : ℕ) where
  size : Fin n → ℕ
  W : Matrix (Fin n) (Fin n) ℝ
  Q : Fin n → ℝ
  α : Fin n → ℝ
  β : Fin n → ℝ
  γ : Fin n → ℝ
  F : Fin n → ℝ → ℝ
  size_pos : ∀ i, 0 < size i
  α_nonneg : ∀ i, 0 ≤ α i
  β_pos : ∀ i, 0 < β i
  γ_pos : ∀ i, 0 < γ i
  F_nonneg : ∀ i x, 0 ≤ F i x
  F_mono : ∀ i, Monotone (F i)

variable {n : ℕ}

/-- The population simplex: both fractions are nonnegative and their sum is at most one
in every population. The first vector records activity and the second refractoriness. -/
def domain (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {z | ∀ i, 0 ≤ z.1 i ∧ 0 ≤ z.2 i ∧ z.1 i + z.2 i ≤ 1}

namespace Model

variable (p : Model n)

/-- Per-sensitive-neuron activation rate at activity `A`. Each contribution to the input
is weighted by the size of the presynaptic population times its connection weight. -/
def activation (A : Fin n → ℝ) (i : Fin n) : ℝ :=
  p.α i * p.F i (input n (Matrix.of fun j k => p.size k * p.W j k) p.Q A i)

/-- The mean-field vector field on active and refractory fractions, with covariances omitted.
In each population the sensitive fraction is `1 - A - R`. The successive fluxes from sensitive
to active, active to refractory and refractory to sensitive are the activation rate times
`1 - A - R`, `β A` and `γ R`. The equations extend to all real coordinates. -/
def field (z : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => -p.β i * z.1 i + p.activation z.1 i * (1 - z.1 i - z.2 i),
   fun i => -p.γ i * z.2 i + p.β i * z.1 i)

/-- The activity field after substituting the instantaneous refractory equilibrium
`R = (β / γ) A`. This substitution imposes no constraint on solutions of the full field. -/
def reduced (A : Fin n → ℝ) (i : Fin n) : ℝ :=
  -p.β i * A i + p.activation A i * (1 - (1 + p.β i / p.γ i) * A i)

/-- A full equilibrium is precisely a zero of the reduced activity field paired with its
unique refractory equilibrium. This equivalence holds even outside the population simplex. -/
theorem field_eq_zero_iff (A R : Fin n → ℝ) :
    p.field (A, R) = 0 ↔ p.reduced A = 0 ∧ ∀ i, R i = p.β i / p.γ i * A i := by
  have hR : (p.field (A, R)).2 = 0 ↔ ∀ i, R i = p.β i / p.γ i * A i := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    change -p.γ i * R i + p.β i * A i = 0 ↔ _
    rw [div_mul_eq_mul_div, eq_div_iff (p.γ_pos i).ne']
    constructor <;> intro h <;> linarith
  rw [Prod.ext_iff, show (0 : (Fin n → ℝ) × (Fin n → ℝ)).2 = 0 from rfl, hR]
  apply and_congr_left
  intro h
  have he : (p.field (A, R)).1 = p.reduced A := by
    funext i
    simp only [field, reduced, h i]
    ring
  rw [he]
  rfl

/-- In firing-rate coordinates `v = β A`, the reduced equation has time constant `1 / β`,
refractory period `1 / β + 1 / γ`, gain `α F`, and weights `size k * W i k / β k`.
The left side is the time constant times the induced velocity of `v`. -/
theorem firing_rate_equation (A : Fin n → ℝ) (i : Fin n) :
    let v := fun k => p.β k * A k
    let w := Matrix.of fun j k => (p.size k : ℝ) * p.W j k / p.β k
    1 / p.β i * (p.β i * p.reduced A i) =
      -v i + (1 - (1 / p.β i + 1 / p.γ i) * v i) * (p.α i * p.F i (input n w p.Q v i)) := by
  intro v w
  have hin : input n w p.Q v i =
      input n (Matrix.of fun j k => p.size k * p.W j k) p.Q A i := by
    unfold input
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [v, w, Matrix.of_apply, ← mul_assoc, div_mul_cancel₀ _ (p.β_pos k).ne']
  rw [hin]
  dsimp only [v, reduced, activation]
  have hb := (p.β_pos i).ne'
  have hg := (p.γ_pos i).ne'
  field_simp

private theorem components {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {t : ℝ}
    (h : HasDerivAt z (p.field (z t)) t) (i : Fin n) :
    HasDerivAt (fun s => (z s).1 i) ((p.field (z t)).1 i) t ∧
    HasDerivAt (fun s => (z s).2 i) ((p.field (z t)).2 i) t := by
  let V := Fin n → ℝ
  exact ⟨hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t h) i,
    hasDerivAt_pi.mp ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t h) i⟩

/-- Along any solution the sensitive fraction has derivative equal to recovery flux minus
activation flux. -/
theorem sensitive_deriv {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {t : ℝ}
    (h : HasDerivAt z (p.field (z t)) t) (i : Fin n) :
    HasDerivAt (fun s => 1 - (z s).1 i - (z s).2 i)
      (-p.activation (z t).1 i * (1 - (z t).1 i - (z t).2 i) + p.γ i * (z t).2 i) t := by
  obtain ⟨ha, hr⟩ := p.components h i
  convert (ha.const_sub 1).sub hr using 1
  dsimp only [field]
  ring

-- A fraction with nonnegative inflow cannot become negative just to the right of `t`.
private theorem transfer {a b t : ℝ} {u v f g : ℝ → ℝ} (ht : t ∈ Ico a b)
    (hu : 0 ≤ u t) (hv₀ : 0 ≤ v t) (hv : ∀ᶠ s in 𝓝[>] t, 0 ≤ v s)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (hd : ∀ s ∈ Icc a b, HasDerivAt u (-f s * u s + g s * v s) s) :
    ∀ᶠ s in 𝓝[>] t, 0 ≤ u s := by
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hv.and (show ∀ᶠ s in 𝓝[>] t, s ∈ Ioc t b from Ioc_mem_nhdsGT ht.2))
  have hcb := (hsub (right_mem_Ioc.mpr hc)).2.2
  filter_upwards [Ioc_mem_nhdsGT hc] with x hx
  refine MathlibExt.Analysis.ODE.nonneg_of_derivative_nonneg_below_zero
    (fun s hs => hd s (Icc_subset_Icc ht.1 hcb hs)) hu ?_ x (Ioc_subset_Icc_self hx)
  intro s hs hs0
  have hv' : 0 ≤ v s := by
    rcases hs.1.eq_or_lt with rfl | h
    · exact hv₀
    · exact (hsub ⟨h, hs.2.le⟩).1
  exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hf s)) hs0)
    (mul_nonneg (hg s) hv')

/-- Every differentiable solution segment of the full equations that starts in the
population simplex stays there throughout the segment. No continuity of the response or
uniqueness of solutions is needed. -/
theorem domain_invariant {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {a b : ℝ}
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (p.field (z t)) t) (h₀ : z a ∈ domain n) :
    MapsTo z (Icc a b) (domain n) := by
  intro x hx i
  let A := fun s => (z s).1 i
  let R := fun s => (z s).2 i
  let S := fun s => 1 - A s - R s
  let r := fun s => p.activation (z s).1 i
  have hr (s : ℝ) : 0 ≤ r s := mul_nonneg (p.α_nonneg i) (p.F_nonneg i _)
  have dA : ∀ s ∈ Icc a b, HasDerivAt A (-p.β i * A s + r s * S s) s :=
    fun s hs => (p.components (hz s hs) i).1
  have dR : ∀ s ∈ Icc a b, HasDerivAt R (-p.γ i * R s + p.β i * A s) s :=
    fun s hs => (p.components (hz s hs) i).2
  have dS : ∀ s ∈ Icc a b, HasDerivAt S (-r s * S s + p.γ i * R s) s :=
    fun s hs => p.sensitive_deriv (hz s hs) i
  let D := {s | 0 ≤ A s ∧ 0 ≤ R s ∧ 0 ≤ S s}
  have hD : IsClosed (D ∩ Icc a b) := by
    have closed {u : ℝ → ℝ} (h : ∀ s ∈ Icc a b, ContinuousAt u s) :=
      isClosed_Icc.isClosed_le (continuousOn_const (c := (0 : ℝ)))
        (show ContinuousOn u (Icc a b) from fun s hs => (h s hs).continuousWithinAt)
    have hA := closed fun s hs => (dA s hs).continuousAt
    have hR := closed fun s hs => (dR s hs).continuousAt
    have hS := closed fun s hs => (dS s hs).continuousAt
    convert hA.inter (hR.inter hS) using 1
    ext s
    simp only [D, mem_inter_iff, mem_ofPred_eq]
    tauto
  have ha : a ∈ D := by
    obtain ⟨ha, hr, hs⟩ := h₀ i
    exact ⟨ha, hr, by dsimp [S, A, R]; linarith⟩
  -- At least one fraction is positive. Propagate its sign around the cycle twice.
  have hstep : ∀ t ∈ D ∩ Ico a b, D ∈ 𝓝[>] t := by
    rintro t ⟨⟨hA, hR, hS⟩, ht⟩
    have ht' := Ico_subset_Icc_self ht
    have cA := (dA t ht').continuousAt
    have cR := (dR t ht').continuousAt
    have cS := (dS t ht').continuousAt
    have hβ := fun _ : ℝ => (p.β_pos i).le
    have hγ := fun _ : ℝ => (p.γ_pos i).le
    have ar := fun h => transfer ht hR hA h hγ hβ dR
    have rs := fun h => transfer ht hS hR h hr hγ dS
    have sa := fun h => transfer ht hA hS h hβ hr dA
    have pos {u : ℝ → ℝ} (hc : ContinuousAt u t) (hp : 0 < u t) :
        ∀ᶠ s in 𝓝[>] t, 0 ≤ u s :=
      (hc.continuousWithinAt (s := Ioi t)).eventually (Ici_mem_nhds hp)
    have hpos : 0 < A t ∨ 0 < R t ∨ 0 < S t := by dsimp [S]; by_contra! h; linarith
    have h := hpos.elim (pos cA) (fun h => h.elim (fun h => sa (rs (pos cR h)))
      (fun h => sa (pos cS h)))
    exact h.and ((ar h).and (rs (ar h)))
  obtain ⟨hA, hR, hS⟩ := hD.Icc_subset_of_forall_mem_nhdsWithin ha hstep hx
  exact ⟨hA, hR, by change A x + R x ≤ 1; dsimp only [S] at hS; linarith⟩

/-- With at least one population, any forward flow of the full equations takes a physical
point of the Wilson–Cowan graph `G` a positive distance off it at all sufficiently small
positive times. The Wilson–Cowan graph is not invariant and is not an attracting set under
the convention requiring invariance. The second clause gives the failure of Lyapunov stability
relative to the population simplex, using distance to `G`. No existence of a flow is asserted. -/
theorem wilsonCowan_escape (hn : 0 < n)
    (φ : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ → (Fin n → ℝ) × (Fin n → ℝ))
    (hφ : ∀ x ∈ domain n, φ x 0 = x ∧ IsIntegralCurveOn (φ x) (fun _ => p.field) (Ici 0)) :
    let G := {x : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, x.2 i = p.β i / p.γ i * x.1 i}
    (∃ x ∈ domain n, x ∈ G ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Metric.infDist (φ x t) G) ∧
    ∃ ε > 0, ∀ δ > 0, ∃ x ∈ domain n, Metric.infDist x G < δ ∧
      ∃ t > 0, ε ≤ Metric.infDist (φ x t) G := by
  intro G
  let V := Fin n → ℝ
  let A := fun k => p.γ k / (p.β k + p.γ k)
  let R := fun k => p.β k / (p.β k + p.γ k)
  let x := (A, R)
  have hd k := add_pos (p.β_pos k) (p.γ_pos k)
  have hsum k : A k + R k = 1 := by
    rw [show A k + R k = (p.γ k + p.β k) / (p.β k + p.γ k) from (add_div ..).symm,
      add_comm, div_self (hd k).ne']
  have hx : x ∈ domain n := fun k =>
    ⟨(div_pos (p.γ_pos k) (hd k)).le, (div_pos (p.β_pos k) (hd k)).le, (hsum k).le⟩
  have hxG : x ∈ G := by
    intro k
    change R k = p.β k / p.γ k * A k
    dsimp only [A, R]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (p.γ_pos k).ne']
  have hG : IsClosed G := by
    simp only [G, ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨h0, hsol⟩ := hφ x hx
  let i : Fin n := ⟨0, hn⟩
  have h := hsol 0 (mem_Ici.mpr le_rfl)
  rw [h0] at h
  have da := hasDerivWithinAt_pi.mp
    ((ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivWithinAt 0 h) i
  have dr := hasDerivWithinAt_pi.mp
    ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivWithinAt 0 h) i
  let gap := fun t => p.β i / p.γ i * (φ x t).1 i - (φ x t).2 i
  have dg : HasDerivWithinAt gap (p.β i / p.γ i * (p.field x).1 i - (p.field x).2 i)
      (Ici 0) 0 := (da.const_mul _).sub dr
  -- With no sensitive mass, activity decreases but the refractory velocity is zero.
  have hr : (p.field x).2 i = 0 := by
    change -p.γ i * R i + p.β i * A i = 0
    dsimp only [A, R]
    ring
  have ha : (p.field x).1 i = -p.β i * A i := by
    change -p.β i * A i + p.activation A i * (1 - A i - R i) = _
    rw [show 1 - A i - R i = 0 by linarith [hsum i], mul_zero, add_zero]
  rw [hr, ha, sub_zero] at dg
  have hneg := mul_neg_of_pos_of_neg (div_pos (p.β_pos i) (p.γ_pos i))
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (p.β_pos i)) (div_pos (p.γ_pos i) (hd i)))
  have escape : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Metric.infDist (φ x t) G := by
    filter_upwards [dg.Ioi_of_Ici.limsup_slope_le' (lt_irrefl _) hneg] with t ht
    apply (hG.notMem_iff_infDist_pos ⟨x, hxG⟩).mp
    intro htG
    have e₀ : gap 0 = 0 := by dsimp [gap]; rw [h0, hxG i, sub_self]
    have et : gap t = 0 := sub_eq_zero.mpr (htG i).symm
    simp [slope_def_field, e₀, et] at ht
  obtain ⟨t, ht, hdist⟩ := (escape.and self_mem_nhdsWithin).exists
  refine ⟨⟨x, hx, hxG, escape⟩, _, ht, fun δ hδ => ⟨x, hx, ?_, t, hdist, le_rfl⟩⟩
  rwa [Metric.infDist_zero_of_mem hxG]

/-- A single population oscillates if its active and refractory fractions admit a nonconstant
periodic solution of positive period on the whole real line, contained in the simplex. -/
def HasCycle (q : Model 1) : Prop :=
  let lift := fun z : ℝ × ℝ => ((fun _ : Fin 1 => z.1), (fun _ : Fin 1 => z.2))
  ∃ u, MathlibExt.Analysis.ODE.PlanarFlowStability.IsPeriodicOrbit
    (fun z => ((q.field (lift z)).1 0, (q.field (lift z)).2 0)) (lift ⁻¹' domain 1) u

end Model

end Domains.Biology.Neuroscience.RefractoryMeanField
