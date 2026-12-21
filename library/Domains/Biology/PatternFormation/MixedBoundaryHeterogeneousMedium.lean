/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-! # Eliminating the exterior layer of an activator–inhibitor system

The physical normal coordinate `x` increases from the interior interface `0` to the reflecting
wall `L`. In the notation of Krause et al., `x = η ζ₁*`, `L = η F` and `k = √ρ`. We start from
the steady transverse equations: the inhibitor has zero second derivative, not arbitrary exterior
kinetics. Thus the results are exact for the one-dimensional layer problem, not a convergence
theorem for the original curved planar domain. For finite relaxation the interface condition is
Robin; the Dirichlet value is recovered in the large-relaxation limit with bounded normal flux.
-/

@[expose] public section

namespace Biology.HeterogeneousBoundaryLayer

open Set Filter
open scoped Topology

/-- The steady transverse equations in physical distance, measured from the interior outwards.
`L > 0` is the width of the exterior.
`p(L) = 0` and `q(L) = 0` are the reflecting wall conditions.
`u' = p` and `p' = ρ (u - R)` hold on `[0,L]` for the activator.
`v' = q` and `q' = 0` hold on `[0,L]` for the inhibitor.
All derivatives are taken within the closed interval; in particular the endpoint slopes are
one-sided. This predicate does not require a positive relaxation rate.
Sources: Krause, Klika, Maini, Headon & Gaffney, *Isolating Patterns in Open Reaction–Diffusion
Systems*, §2.1, inhibitor equation preceding (8) and (8), doi:10.1007/s11538-021-00913-4. -/
def IsSteadyLayer (ρ R L : ℝ) (u p v q : ℝ → ℝ) : Prop :=
  0 < L ∧ p L = 0 ∧ q L = 0 ∧ ∀ x ∈ Icc 0 L,
    HasDerivWithinAt u (p x) (Icc 0 L) x ∧
    HasDerivWithinAt p (ρ * (u x - R)) (Icc 0 L) x ∧
    HasDerivWithinAt v (q x) (Icc 0 L) x ∧ HasDerivWithinAt q 0 (Icc 0 L) x

private theorem eq_of_zero_slope {f : ℝ → ℝ} {L x y : ℝ}
    (h : ∀ z ∈ Icc 0 L, HasDerivWithinAt f 0 (Icc 0 L) z)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) : f x = f y := by
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h
    (fun _ _ => le_of_eq (norm_zero : ‖(0 : ℝ)‖ = 0)) (convex_Icc 0 L) hy hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using b) (norm_nonneg _)))

-- Transport either exponential mode from the reflecting wall to the observation point.
private theorem transport_mode {ρ R L : ℝ} {u p v q : ℝ → ℝ}
    (h : IsSteadyLayer ρ R L u p v q) {r x : ℝ} (hr : ρ = r ^ 2) (hx : x ∈ Icc 0 L) :
    p x + r * (u x - R) = r * (u L - R) * Real.exp (r * (x - L)) := by
  obtain ⟨hL, hpL, _, hd⟩ := h
  let m (y : ℝ) := (p y + r * (u y - R)) * Real.exp (r * (x - y))
  have hm (y : ℝ) (hy : y ∈ Icc 0 L) : HasDerivWithinAt m 0 (Icc 0 L) y := by
    obtain ⟨hu, hp, _, _⟩ := hd y hy
    have he := (((hasDerivAt_id y).const_sub x).const_mul r).exp.hasDerivWithinAt
      (s := Icc 0 L)
    apply ((hp.add ((hu.sub_const R).const_mul r)).mul he).congr_deriv
    dsimp
    rw [hr]
    ring
  simpa [m, hpL] using eq_of_zero_slope hm hx (right_mem_Icc.mpr hL.le)

/-- The wall amplitude `A = u(L) - R` determines both exterior profiles.
`k > 0` is the square root of the relaxation rate.
`L > 0`, and the reflecting layer satisfies `u' = p`, `p' = k²(u-R)`, `v' = q`, `q' = 0`
on `[0,L]`, with `p(L) = q(L) = 0` and one-sided derivatives at the endpoints.
`0 ≤ x ≤ L` is the observation point.
Then `u(x) = R + A cosh(k(L-x))`, `p(x) = -k A sinh(k(L-x))`, `v(x) = v(L)` and `q(x) = 0`.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (8)–(10) and the preceding inhibitor calculation, doi:10.1007/s11538-021-00913-4. -/
theorem steadyProfiles {k R L x : ℝ} {u p v q : ℝ → ℝ} (hk : 0 < k)
    (h : IsSteadyLayer (k ^ 2) R L u p v q) (hx : x ∈ Icc 0 L) :
    u x = R + (u L - R) * Real.cosh (k * (L - x)) ∧
    p x = -k * (u L - R) * Real.sinh (k * (L - x)) ∧ v x = v L ∧ q x = 0 := by
  have plus := transport_mode h (r := k) rfl hx
  have minus := transport_mode h (r := -k) (by ring) hx
  rw [show k * (x - L) = -(k * (L - x)) by ring] at plus
  rw [show -k * (x - L) = k * (L - x) by ring] at minus
  obtain ⟨hL, _, hqL, hd⟩ := h
  have hq (y : ℝ) (hy : y ∈ Icc 0 L) : q y = 0 :=
    (eq_of_zero_slope (fun z hz => (hd z hz).2.2.2) hy (right_mem_Icc.mpr hL.le)).trans hqL
  refine ⟨?_, ?_, ?_, hq x hx⟩
  · apply mul_left_cancel₀ hk.ne' (a := k)
    rw [Real.cosh_eq]
    linear_combination (plus - minus) / 2
  · rw [Real.sinh_eq]
    linear_combination (plus + minus) / 2
  · apply eq_of_zero_slope _ hx (right_mem_Icc.mpr hL.le)
    exact fun z hz => (hd z hz).2.2.1.congr_deriv (hq z hz)

private theorem coshLayer {k R L A b : ℝ} (hL : 0 < L) :
    IsSteadyLayer (k ^ 2) R L (fun x => R + A * Real.cosh (k * (L - x)))
      (fun x => -k * A * Real.sinh (k * (L - x))) (fun _ => b) (fun _ => 0) := by
  refine ⟨hL, by simp, rfl, fun x _ => ?_⟩
  have d : HasDerivAt (fun y : ℝ => k * (L - y)) (-k) x := by
    simpa using ((hasDerivAt_id x).const_sub L).const_mul k
  refine ⟨((d.cosh.const_mul A).const_add R).hasDerivWithinAt.congr_deriv (by ring),
    (d.sinh.const_mul (-k * A)).hasDerivWithinAt.congr_deriv (by ring),
    hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩

/-- Elimination of the exterior layer gives a Robin and a Neumann condition at the interface.
`k > 0` is the square root of the relaxation rate.
`L > 0` is the exterior width.
For arbitrary concentrations `a, b` and normal slopes `j, d`, all measured at `0` in the
outward direction, these traces extend to solutions of `u'' = k²(u-R)`, `v'' = 0` on `[0,L]`
with zero wall slopes if and only if `j = -k tanh(kL)(a-R)` and `d = 0`. The inhibitor
concentration `b` is unrestricted.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (8)–(10), doi:10.1007/s11538-021-00913-4; the finite-width equivalence is derived here. -/
theorem exists_steadyLayer_iff {k R L a b j d : ℝ} (hk : 0 < k) (hL : 0 < L) :
    (∃ u p v q : ℝ → ℝ, IsSteadyLayer (k ^ 2) R L u p v q ∧
      u 0 = a ∧ p 0 = j ∧ v 0 = b ∧ q 0 = d) ↔
      j = -k * Real.tanh (k * L) * (a - R) ∧ d = 0 := by
  have hc := (Real.cosh_pos (k * L)).ne'
  constructor
  · rintro ⟨u, p, v, q, h, rfl, rfl, rfl, rfl⟩
    obtain ⟨hu, hp, _, hq⟩ := steadyProfiles hk h (left_mem_Icc.mpr hL.le)
    simp only [sub_zero] at hu hp
    refine ⟨?_, hq⟩
    rw [hp, hu, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · rintro ⟨rfl, rfl⟩
    let A := (a - R) / Real.cosh (k * L)
    refine ⟨_, _, _, _, coshLayer (k := k) (R := R) (A := A) (b := b) hL, ?_, ?_, rfl, rfl⟩
    · simp [A, hc]
    · dsimp [A]
      rw [sub_zero, Real.tanh_eq_sinh_div_cosh]
      ring

/-- The displacement from `R` is the sum of a decaying exponential and its wall reflection.
`k > 0` is the square root of the relaxation rate.
`L > 0`, and `u'' = k²(u-R)`, `v'' = 0` on `[0,L]`, with both slopes zero at the wall.
`0 ≤ x ≤ L` is the observation point.
Then `u(x)-R = (u(0)-R) (exp(-kx) + exp(-k(2L-x))) / (1 + exp(-2kL))`.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eq. (9), doi:10.1007/s11538-021-00913-4; the two-exponential identity is derived here. -/
theorem reflectedDecay {k R L x : ℝ} {u p v q : ℝ → ℝ} (hk : 0 < k)
    (h : IsSteadyLayer (k ^ 2) R L u p v q) (hx : x ∈ Icc 0 L) :
    u x - R = (u 0 - R) * (Real.exp (-(k * x)) + Real.exp (-(k * (2 * L - x)))) /
      (1 + Real.exp (-(2 * k * L))) := by
  have factors (y : ℝ) : 2 * Real.cosh (k * (L - y)) * Real.exp (-(k * L)) =
      Real.exp (-(k * y)) + Real.exp (-(k * (2 * L - y))) := by
    rw [Real.cosh_eq]
    calc
      _ = Real.exp (k * (L - y)) * Real.exp (-(k * L)) +
          Real.exp (-(k * (L - y))) * Real.exp (-(k * L)) := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
  have den := factors 0
  simp only [sub_zero, mul_zero, neg_zero, Real.exp_zero] at den
  have hz : k * (2 * L) = 2 * k * L := by ring
  rw [hz] at den
  apply (eq_div_iff (by positivity : 1 + Real.exp (-(2 * k * L)) ≠ 0)).2
  rw [(steadyProfiles hk h hx).1,
    (steadyProfiles hk h (left_mem_Icc.mpr h.1.le)).1, sub_zero, ← den, ← factors x]
  ring

/-- The interface slope controls the deviation of the activator throughout the layer.
`k > 0` is the square root of the relaxation rate.
`L > 0`, and `u'' = k²(u-R)`, `v'' = 0` on `[0,L]`, with both slopes zero at the wall.
`1 ≤ kL` means that the exterior is at least one decay length wide.
`0 ≤ x ≤ L` is any observation point.
Then `|u(x)-R| ≤ 2|p(0)|/k`, where `p(0)` is the outward activator slope.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (10)–(11) and estimate after (11), doi:10.1007/s11538-021-00913-4;
the explicit constant for `kL ≥ 1` is derived here. -/
theorem deviation_le {k R L x : ℝ} {u p v q : ℝ → ℝ} (hk : 0 < k)
    (h : IsSteadyLayer (k ^ 2) R L u p v q) (hthick : 1 ≤ k * L) (hx : x ∈ Icc 0 L) :
    |u x - R| ≤ 2 * |p 0| / k := by
  have hu := (steadyProfiles hk h hx).1
  have hp := (steadyProfiles hk h (left_mem_Icc.mpr h.1.le)).2.1
  rw [sub_zero] at hp
  have ht : 0 ≤ k * L := zero_le_one.trans hthick
  have hs : 1 ≤ Real.sinh (k * L) := hthick.trans (Real.self_le_sinh_iff.mpr ht)
  have he : Real.exp (-(k * L)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hc : Real.cosh (k * L) ≤ 2 * Real.sinh (k * L) := by
    linarith [Real.cosh_sub_sinh (x := k * L)]
  have hcx : Real.cosh (k * (L - x)) ≤ Real.cosh (k * L) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hx.2)), abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hx.1) hk.le
  rw [hu, add_sub_cancel_left, abs_mul, abs_of_pos (Real.cosh_pos _), hp, abs_mul, abs_mul,
    abs_neg, abs_of_pos hk, abs_of_nonneg (zero_le_one.trans hs)]
  apply (le_div_iff₀ hk).2
  calc
    _ ≤ (|u L - R| * (2 * Real.sinh (k * L))) * k := by gcongr; exact hcx.trans hc
    _ = _ := by ring

/-- Mixed Dirichlet–Neumann limit for the steady transverse equations with a common level `R`.
`kₙ > 0` for every `n`.
Each layer has width `Lₙ > 0` and satisfies `uₙ'' = kₙ²(uₙ-R)`, `vₙ'' = 0` on `[0,Lₙ]`,
with both slopes zero at the wall. Write `pₙ, qₙ` for the normal slopes.
`kₙ → ∞` as `n → ∞`.
`kₙ Lₙ ≥ 1` eventually.
`|pₙ(0)| ≤ M` eventually for a fixed real `M`.
`0 ≤ xₙ ≤ Lₙ` for every `n`.
Then `uₙ(xₙ) → R` and `qₙ(0) = 0` for every `n`.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (9)–(12), doi:10.1007/s11538-021-00913-4; sequence formulation derived here. -/
theorem mixedBoundaryLimit {k L x : ℕ → ℝ} {u p v q : ℕ → ℝ → ℝ} {R M : ℝ}
    (hk : ∀ n, 0 < k n) (h : ∀ n, IsSteadyLayer (k n ^ 2) R (L n) (u n) (p n) (v n) (q n))
    (hk_top : Tendsto k atTop atTop) (hL : ∀ᶠ n in atTop, 1 ≤ k n * L n)
    (hM : ∀ᶠ n in atTop, |p n 0| ≤ M) (hx : ∀ n, x n ∈ Icc 0 (L n)) :
    Tendsto (fun n => u n (x n)) atTop (𝓝 R) ∧ ∀ n, q n 0 = 0 := by
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, fun n =>
    (steadyProfiles (hk n) (h n) (left_mem_Icc.mpr (h n).1.le)).2.2.2⟩
  filter_upwards [hL, hM, hk_top.eventually (eventually_gt_atTop (2 * M / ε))] with n hn hpn hkn
  rw [Real.dist_eq]
  apply (deviation_le (hk n) (h n) hn (hx n)).trans_lt
  apply (div_lt_iff₀ (hk n)).2
  linarith [(div_lt_iff₀ hε).mp hkn]

/-- Classical interior steady equations on a physical interval ending at the interface `0`.
`a < 0` is its left endpoint; no boundary condition there is needed for interface elimination.
`D > 0` is the inhibitor diffusivity, while the activator diffusivity is one.
The two reaction terms along the profiles are continuous on `[a,0]`.
On `[a,0]`, `u' = p`, `p' = -f(u,v)`, `v' = q`, and `q' = -g(u,v)/D`, with derivatives
one-sided at the endpoints. Thus `p` and `D q` are the two diffusive normal derivatives
weighted by their diffusivities, in the same increasing coordinate on both sides.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eq. (12), doi:10.1007/s11538-021-00913-4; classical interval formulation. -/
def IsInteriorSteady (a D : ℝ) (f g : ℝ → ℝ → ℝ) (u p v q : ℝ → ℝ) : Prop :=
  a < 0 ∧ 0 < D ∧ ContinuousOn (fun x => f (u x) (v x)) (Icc a 0) ∧
    ContinuousOn (fun x => g (u x) (v x)) (Icc a 0) ∧ ∀ x ∈ Icc a 0,
      HasDerivWithinAt u (p x) (Icc a 0) x ∧
      HasDerivWithinAt p (-f (u x) (v x)) (Icc a 0) x ∧
      HasDerivWithinAt v (q x) (Icc a 0) x ∧
      HasDerivWithinAt q (-g (u x) (v x) / D) (Icc a 0) x

/-- Integral balance across the two layers, written without any interface trace equality.
For the inner profiles `u,v`, outer profiles `U,V` and their increasing-coordinate slopes
`p,q,P,Q`, the net concentration increments from `a` to `L` equal the integrals of the slopes
on the two pieces. The net increments of `p` and `D q` equal the integrated negative reactions:
`-f(u,v)` and `-g(u,v)` inside, `ρ(U-R)` and zero outside. These are the four balances in the
absence of a point source or a jump in concentration. The interval application has `a < 0 < L`.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (6)–(8), (12), doi:10.1007/s11538-021-00913-4; one-dimensional integral balance. -/
def HasLayerBalance (a L D ρ R : ℝ) (f g : ℝ → ℝ → ℝ) (u p v q U P V Q : ℝ → ℝ) : Prop :=
  U L - u a = (∫ x in a..0, p x) + (∫ x in 0..L, P x) ∧
  P L - p a = (∫ x in a..0, -f (u x) (v x)) + (∫ x in 0..L, ρ * (U x - R)) ∧
  V L - v a = (∫ x in a..0, q x) + (∫ x in 0..L, Q x) ∧
  D * Q L - D * q a = ∫ x in a..0, -g (u x) (v x)

private theorem integrate_slope {a b : ℝ} {F J : ℝ → ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (J x) (Icc a b) x)
    (hJ : ContinuousOn J (Icc a b)) : (∫ x in a..b, J x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx => (hF x hx).continuousWithinAt)
    (fun x hx => (hF x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hJ.intervalIntegrable_of_Icc hab)

/-- On piecewise classical steady profiles, the whole-interval balances are equivalent to
continuity of both concentrations and both normal fluxes across the interface at `0`.
The interior on `[a,0]` has `a < 0`, `D > 0`, continuous reactions along the profiles,
`u' = p`, `p' = -f(u,v)`, `v' = q`, `D q' = -g(u,v)`.
The exterior on `[0,L]` has `L > 0`, `U' = P`, `P' = ρ(U-R)`, `V' = Q`, `Q' = 0`, and
`P(L) = Q(L) = 0`. Endpoint derivatives on either interval are one-sided.
Fluxes are compared in the same orientation, with weights one and `D`, respectively.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
flux matching around (7), doi:10.1007/s11538-021-00913-4;
the interval equivalence is derived here. -/
theorem layerBalance_iff_traces {a L D ρ R : ℝ} {f g : ℝ → ℝ → ℝ} {u p v q U P V Q : ℝ → ℝ}
    (hi : IsInteriorSteady a D f g u p v q) (he : IsSteadyLayer ρ R L U P V Q) :
    HasLayerBalance a L D ρ R f g u p v q U P V Q ↔
      U 0 = u 0 ∧ P 0 = p 0 ∧ V 0 = v 0 ∧ D * Q 0 = D * q 0 := by
  obtain ⟨ha, hD, hf, hg, di⟩ := hi
  obtain ⟨hL, _, _, de⟩ := he
  have iU := integrate_slope ha.le (fun x hx => (di x hx).1)
    (fun x hx => (di x hx).2.1.continuousWithinAt)
  have iP := integrate_slope ha.le (fun x hx => (di x hx).2.1) hf.neg
  have iV := integrate_slope ha.le (fun x hx => (di x hx).2.2.1)
    (fun x hx => (di x hx).2.2.2.continuousWithinAt)
  have dflux (x : ℝ) (hx : x ∈ Icc a 0) :
      HasDerivWithinAt (fun y => D * q y) (-g (u x) (v x)) (Icc a 0) x := by
    apply ((di x hx).2.2.2.const_mul D).congr_deriv
    field_simp
  have iQ := integrate_slope ha.le dflux hg.neg
  have eU := integrate_slope hL.le (fun x hx => (de x hx).1)
    (fun x hx => (de x hx).2.1.continuousWithinAt)
  have cU : ContinuousOn U (Icc 0 L) := fun x hx => (de x hx).1.continuousWithinAt
  have eP := integrate_slope hL.le (fun x hx => (de x hx).2.1)
    (continuousOn_const.mul (cU.sub continuousOn_const))
  have eV := integrate_slope hL.le (fun x hx => (de x hx).2.2.1)
    (fun x hx => (de x hx).2.2.2.continuousWithinAt)
  have eQ := eq_of_zero_slope (fun x hx => (de x hx).2.2.2)
    (right_mem_Icc.mpr hL.le) (left_mem_Icc.mpr hL.le)
  unfold HasLayerBalance
  rw [iU, iP, iV, iQ, eU, eP, eV, eQ]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith⟩

/-- An interior steady solution extends across the interface to a reflecting exterior satisfying
all four integral balances if and only if it satisfies the Robin–Neumann boundary conditions.
The interior on `[a,0]` has `a < 0`, `D > 0`, continuous reactions along the profiles,
`u' = p`, `p' = -f(u,v)`, `v' = q`, `D q' = -g(u,v)`.
`k > 0` is the square root of the exterior relaxation rate.
`L > 0` is the exterior width.
Then an exterior with `U'' = k²(U-R)`, `V'' = 0` and a reflecting wall matches the interior
precisely when `p(0) = -k tanh(kL)(u(0)-R)` and `q(0) = 0`. No inhibitor value is prescribed.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (7)–(12), doi:10.1007/s11538-021-00913-4; the finite-width equivalence is derived here. -/
theorem exists_balancedExtension_iff {a L D k R : ℝ} {f g : ℝ → ℝ → ℝ} {u p v q : ℝ → ℝ}
    (hi : IsInteriorSteady a D f g u p v q) (hk : 0 < k) (hL : 0 < L) :
    (∃ U P V Q : ℝ → ℝ, IsSteadyLayer (k ^ 2) R L U P V Q ∧
      HasLayerBalance a L D (k ^ 2) R f g u p v q U P V Q) ↔
      p 0 = -k * Real.tanh (k * L) * (u 0 - R) ∧ q 0 = 0 := by
  rw [← exists_steadyLayer_iff (b := v 0) hk hL]
  constructor
  · rintro ⟨U, P, V, Q, he, hb⟩
    obtain ⟨hu, hp, hv, hq⟩ := (layerBalance_iff_traces hi he).mp hb
    exact ⟨U, P, V, Q, he, hu, hp, hv, mul_left_cancel₀ hi.2.1.ne' hq⟩
  · rintro ⟨U, P, V, Q, he, hu, hp, hv, hq⟩
    exact ⟨U, P, V, Q, he, (layerBalance_iff_traces hi he).mpr
      ⟨hu, hp, hv, congrArg (D * ·) hq⟩⟩

/-- Mixed boundary limit for the *interior* traces of balanced two-layer solutions.
For every `n`, the interior profile on `[a,0]` satisfies the classical steady equations with
`a < 0`, `D > 0` and continuous reaction terms along the profile.
`kₙ > 0` for every `n`.
Each interior solution has a reflecting exterior of positive width `Lₙ`, relaxation `kₙ²`
toward the same `R`, and zero inhibitor curvature, satisfying all four whole-interval balances.
`kₙ → ∞` as `n → ∞`.
`kₙ Lₙ ≥ 1` eventually.
The interior slopes obey `|pₙ(0)| ≤ M` eventually, for a fixed real `M`.
Then the interior activator values at the interface tend to `R`, and every interior inhibitor
slope there is zero. This asserts a trace limit, not convergence of the interior profiles.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (7)–(12), doi:10.1007/s11538-021-00913-4; interval trace formulation derived here. -/
theorem interiorMixedBoundaryLimit {a D R M : ℝ} {f g : ℝ → ℝ → ℝ} {k L : ℕ → ℝ}
    {u p v q : ℕ → ℝ → ℝ} (hi : ∀ n, IsInteriorSteady a D f g (u n) (p n) (v n) (q n))
    (hk : ∀ n, 0 < k n)
    (hext : ∀ n, ∃ U P V Q : ℝ → ℝ, IsSteadyLayer (k n ^ 2) R (L n) U P V Q ∧
      HasLayerBalance a (L n) D (k n ^ 2) R f g (u n) (p n) (v n) (q n) U P V Q)
    (hk_top : Tendsto k atTop atTop) (hL : ∀ᶠ n in atTop, 1 ≤ k n * L n)
    (hM : ∀ᶠ n in atTop, |p n 0| ≤ M) :
    Tendsto (fun n => u n 0) atTop (𝓝 R) ∧ ∀ n, q n 0 = 0 := by
  choose U P V Q he hb using hext
  have tr n := (layerBalance_iff_traces (hi n) (he n)).mp (hb n)
  have hP : ∀ᶠ n in atTop, |P n 0| ≤ M := hM.mono fun n hn => (tr n).2.1 ▸ hn
  obtain ⟨hu, hq⟩ := mixedBoundaryLimit (x := fun _ => 0) hk he hk_top hL hP
    (fun n => left_mem_Icc.mpr (he n).1.le)
  exact ⟨hu.congr (fun n => (tr n).1), fun n =>
    (mul_left_cancel₀ (hi n).2.1.ne' (tr n).2.2.2).symm.trans (hq n)⟩

end Biology.HeterogeneousBoundaryLayer
