/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RadialDrift
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import MathlibExt.Topology.ConwayKnotShared
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.ProjIcc

/-!
# Radial drift with a squared radial factor: a unit circle that attracts from inside

For the planar system $x' = y + (x^2 + y^2 - 1)^2 x$, $y' = -x + (x^2 + y^2 - 1)^2 y$
(`MathlibExt.Analysis.ODE.radialDriftField 2`), the unit circle is a periodic orbit. Solutions
starting inside it, away from the origin, spiral outward toward it, and the radius is unbounded
along solutions starting outside it.

## Main results

* `WantedExt.Dynamics.RadialDriftUnitCircle.unitCircle_attracts_only_from_inside`: the unit circle
  attracts only from inside, with the polar form of every solution and the monotonicity of its
  radius.
* `MathlibExt.Analysis.ODE.RadialDriftAttracting.hasDerivWithinAt_normSq`: for every natural
  number $k$, the squared radius $\rho$ of a solution of `radialDriftField k` satisfies
  $\rho' = 2 \rho (\rho - 1)^k$.
* `MathlibExt.Analysis.ODE.RadialDriftAttracting.hasDerivAt_polarCurve`: for every natural number
  $k$, the curve $(R(t) \cos(\varphi_0 - t), R(t) \sin(\varphi_0 - t))$ solves the system with
  radial factor $(x^2 + y^2 - 1)^k$ at every time where $R' = R (R^2 - 1)^k$.
* `MathlibExt.Analysis.ODE.RadialDriftAttracting.eq_polar`: for every natural number $k$, a
  solution on $[0, T]$ whose radius stays positive has the polar form
  $(r(t) \cos(\varphi_0 - t), r(t) \sin(\varphi_0 - t))$, with $\varphi_0$ the argument of its
  initial point.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§8.4, Example 8.4.2,
  pp. 374–375, and Figure 8.11, p. 375) (not read; unverified)][lebl2026diffyqs]
-/

set_option autoImplicit false

public section

open Filter Set Topology
open MathlibExt.Analysis.ODE (radialDriftField)

namespace MathlibExt.Analysis.ODE.RadialDriftAttracting

/-- **Squared radius along a solution of a radial-drift system.** Let $k$ be a natural number, let
$\gamma(u) = (x(u), y(u))$ be a curve in the plane and let $\rho(u) = x(u)^2 + y(u)^2$ be its
squared radius. If $\gamma$ has derivative, within a set $s$ at a time $t$, equal to the field
$\bigl(y + (x^2 + y^2 - 1)^k x,\ -x + (x^2 + y^2 - 1)^k y\bigr)$ at $(x, y) = \gamma(t)$, then
$\rho$ has derivative $2 \rho(t) (\rho(t) - 1)^k$ at $t$, within the same set. For $k = 0$ the
radial factor is $1$ and the derivative is $2 \rho(t)$.

Source: derived here. -/
theorem hasDerivWithinAt_normSq (k : ℕ) {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (radialDriftField k (γ t)) s t) :
    HasDerivWithinAt (fun u => (γ u).1 ^ 2 + (γ u).2 ^ 2)
      (2 * ((γ t).1 ^ 2 + (γ t).2 ^ 2) * ((γ t).1 ^ 2 + (γ t).2 ^ 2 - 1) ^ k) s t := by
  have hx : HasDerivWithinAt (fun u => (γ u).1) (radialDriftField k (γ t)).1 s t := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have hy : HasDerivWithinAt (fun u => (γ u).2) (radialDriftField k (γ t)).2 s t := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have h := (hx.pow 2).add (hy.pow 2)
  convert h using 1
  simp only [radialDriftField, Nat.cast_ofNat]
  ring

/-- **A polar curve solving a radial-drift system.** Let $k$ be a natural number, $\varphi_0$ a real
number and $R$ a real function of time, and consider the curve
$\gamma(s) = (R(s) \cos(\varphi_0 - s),\ R(s) \sin(\varphi_0 - s))$. If $R$ has derivative
$R(t) (R(t)^2 - 1)^k$ at a time $t$, then $\gamma$ has derivative at $t$ equal to the field
$\bigl(y + (x^2 + y^2 - 1)^k x,\ -x + (x^2 + y^2 - 1)^k y\bigr)$ at $(x, y) = \gamma(t)$. The value
$R(t)$ may be negative or zero; when $R(t) = 0$ the curve passes through the stationary origin.

Source: derived here. -/
theorem hasDerivAt_polarCurve (k : ℕ) {R : ℝ → ℝ} {φ₀ t : ℝ}
    (hR : HasDerivAt R (R t * (R t ^ 2 - 1) ^ k) t) :
    HasDerivAt (fun s => (R s * Real.cos (φ₀ - s), R s * Real.sin (φ₀ - s)))
      (radialDriftField k (R t * Real.cos (φ₀ - t), R t * Real.sin (φ₀ - t))) t := by
  have hlin : HasDerivAt (fun s : ℝ => φ₀ - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub φ₀
  have hcos := (Real.hasDerivAt_cos (φ₀ - t)).comp t hlin
  have hsin := (Real.hasDerivAt_sin (φ₀ - t)).comp t hlin
  have hpy : (R t * Real.cos (φ₀ - t)) ^ 2 + (R t * Real.sin (φ₀ - t)) ^ 2 = R t ^ 2 := by
    have := Real.cos_sq_add_sin_sq (φ₀ - t)
    linear_combination R t ^ 2 * this
  refine ((hR.mul hcos).prodMk (hR.mul hsin)).congr_deriv ?_
  simp only [radialDriftField, hpy, Function.comp_apply, Prod.mk.injEq]
  constructor <;> ring

/-- **Polar form of a solution of a radial-drift system.** Let $k$ be a natural number and let
$\gamma(t) = (x(t), y(t))$ solve the system
$x' = y + (x^2 + y^2 - 1)^k x$, $y' = -x + (x^2 + y^2 - 1)^k y$ on $[0, T]$ (one-sided derivatives
at the ends), with $\rho(t) = x(t)^2 + y(t)^2 > 0$ for every $t \in [0, T]$. Let $\varphi_0$ be the
argument of $x(0) + i y(0)$ (the principal argument, in $(-\pi, \pi]$). Then for every
$t \in [0, T]$,

$$\gamma(t) = \bigl(r(t) \cos(\varphi_0 - t),\ r(t) \sin(\varphi_0 - t)\bigr), \qquad
r(t) = \sqrt{\rho(t)}.$$

For $T < 0$ the interval is empty and the claim is vacuous.

Source: derived here. -/
theorem eq_polar (k : ℕ) {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ => radialDriftField k) (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2) :
    ∀ t ∈ Icc 0 T, γ t =
      (Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2) * Real.cos (Complex.arg ⟨(γ 0).1, (γ 0).2⟩ - t),
        Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2) * Real.sin (Complex.arg ⟨(γ 0).1, (γ 0).2⟩ - t)) := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  set ρ : ℝ → ℝ := fun u => (γ u).1 ^ 2 + (γ u).2 ^ 2 with hρ
  set R : ℝ → ℝ := fun u => Real.sqrt (ρ u) with hR
  -- the two rotated coordinates `(x cos u - y sin u, x sin u + y cos u)`, divided by the radius
  set C : ℝ → ℝ := fun u => ((γ u).1 * Real.cos u - (γ u).2 * Real.sin u) / R u with hC
  set S : ℝ → ℝ := fun u => ((γ u).1 * Real.sin u + (γ u).2 * Real.cos u) / R u with hS
  have hder : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt C 0 (Icc 0 T) u ∧ HasDerivWithinAt S 0 (Icc 0 T) u := by
    intro u hu
    have hx : HasDerivWithinAt (fun v => (γ v).1) (radialDriftField k (γ u)).1 (Icc 0 T) u := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u (hγ u hu)
    have hy : HasDerivWithinAt (fun v => (γ v).2) (radialDriftField k (γ u)).2 (Icc 0 T) u := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u (hγ u hu)
    have hρu : 0 < (γ u).1 ^ 2 + (γ u).2 ^ 2 := hpos u hu
    have hRd := (hasDerivWithinAt_normSq k (hγ u hu)).sqrt hρu.ne'
    have hRu : Real.sqrt ((γ u).1 ^ 2 + (γ u).2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hρu).ne'
    have hRsq : Real.sqrt ((γ u).1 ^ 2 + (γ u).2 ^ 2) ^ 2 = (γ u).1 ^ 2 + (γ u).2 ^ 2 :=
      Real.sq_sqrt hρu.le
    have hc := (Real.hasDerivAt_cos u).hasDerivWithinAt (s := Icc 0 T)
    have hs := (Real.hasDerivAt_sin u).hasDerivWithinAt (s := Icc 0 T)
    -- after clearing the radius, both derivatives vanish identically
    have alg : ∀ (x y c s x' y' ρ' : ℝ), ρ' ≠ 0 → ρ' ^ 2 = x ^ 2 + y ^ 2 →
        x' = y + (x ^ 2 + y ^ 2 - 1) ^ k * x → y' = -x + (x ^ 2 + y ^ 2 - 1) ^ k * y →
        ((x' * c + x * -s - (y' * s + y * c)) * ρ' -
            (x * c - y * s) * (2 * (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 - 1) ^ k / (2 * ρ'))) /
          ρ' ^ 2 = 0 ∧
        ((x' * s + x * c + (y' * c + y * -s)) * ρ' -
            (x * s + y * c) * (2 * (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 - 1) ^ k / (2 * ρ'))) /
          ρ' ^ 2 = 0 := by
      intro x y c s x' y' ρ' h0 h2 hx' hy'
      have e : 2 * (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 - 1) ^ k / (2 * ρ') =
          ρ' * (x ^ 2 + y ^ 2 - 1) ^ k := by
        rw [← h2]
        field_simp
      rw [e, hx', hy']
      constructor <;> ring
    obtain ⟨a₁, a₂⟩ := alg (γ u).1 (γ u).2 (Real.cos u) (Real.sin u)
      (radialDriftField k (γ u)).1 (radialDriftField k (γ u)).2 _ hRu hRsq rfl rfl
    refine ⟨?_, ?_⟩
    · convert ((hx.mul hc).sub (hy.mul hs)).div hRd hRu using 1
      simp only [Pi.sub_apply, Pi.mul_apply]
      exact a₁.symm
    · convert ((hx.mul hs).add (hy.mul hc)).div hRd hRu using 1
      simp only [Pi.add_apply, Pi.mul_apply]
      exact a₂.symm
  have hnhds : ∀ x ∈ Ico 0 T, Icc 0 T ∈ 𝓝[≥] x := fun x hx =>
    mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)
  have hCt : C t = C 0 :=
    constant_of_has_deriv_right_zero (fun u hu => (hder u hu).1.continuousWithinAt)
      (fun x hx => (hder x (Ico_subset_Icc_self hx)).1.mono_of_mem_nhdsWithin (hnhds x hx)) t ht
  have hSt : S t = S 0 :=
    constant_of_has_deriv_right_zero (fun u hu => (hder u hu).2.continuousWithinAt)
      (fun x hx => (hder x (Ico_subset_Icc_self hx)).2.mono_of_mem_nhdsWithin (hnhds x hx)) t ht
  -- the initial values of the two quotients are the cosine and sine of the argument
  set z : ℂ := ⟨(γ 0).1, (γ 0).2⟩ with hz
  have hR0 : 0 < R 0 := Real.sqrt_pos.2 (hpos 0 h0)
  have hnorm : ‖z‖ = R 0 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    simp only [hR, hρ]
    congr 1
    ring
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; exact hR0.ne hnorm
  have hC0 : C 0 = Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz0, hnorm]
    simp [hC, hz]
  have hS0 : S 0 = Real.sin (Complex.arg z) := by
    rw [Complex.sin_arg, hnorm]
    simp [hS, hz]
  have hRt : 0 < R t := Real.sqrt_pos.2 (hpos t ht)
  have e₁ : (γ t).1 * Real.cos t - (γ t).2 * Real.sin t = R t * Real.cos (Complex.arg z) := by
    have h := hCt.trans hC0
    simp only [hC] at h
    rw [div_eq_iff hRt.ne'] at h
    linarith
  have e₂ : (γ t).1 * Real.sin t + (γ t).2 * Real.cos t = R t * Real.sin (Complex.arg z) := by
    have h := hSt.trans hS0
    simp only [hS] at h
    rw [div_eq_iff hRt.ne'] at h
    linarith
  have htrig := Real.sin_sq_add_cos_sq t
  refine Prod.ext ?_ ?_
  · simp only [Real.cos_sub]
    linear_combination Real.cos t * e₁ + Real.sin t * e₂ - (γ t).1 * htrig
  · simp only [Real.sin_sub]
    linear_combination Real.cos t * e₂ - Real.sin t * e₁ - (γ t).2 * htrig

/-! ### The time along the squared radius -/

-- Along a solution with squared radius `ρ ∉ {0, 1}`, `ρ' = 2 ρ (ρ - 1)²`, and this function has
-- derivative `1 / (ρ (ρ - 1)²)`, so its value along the solution grows like `2 t`.
private noncomputable def radialTime (ρ : ℝ) : ℝ := Real.log ρ - Real.log (ρ - 1) - (ρ - 1)⁻¹

private theorem hasDerivAt_radialTime {ρ : ℝ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    HasDerivAt radialTime (1 / (ρ * (ρ - 1) ^ 2)) ρ := by
  have h1' : ρ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 ρ := (hasDerivAt_id ρ).sub_const 1
  have h := ((Real.hasDerivAt_log h0).sub ((Real.hasDerivAt_log h1').comp ρ hsub)).sub
    (hsub.inv h1')
  convert h using 1
  · funext x
    simp [radialTime, Function.comp_def]
  · field_simp
    ring

private theorem continuousOn_radialTime {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0 ∧ x ≠ 1) :
    ContinuousOn radialTime s := fun x hx =>
  (hasDerivAt_radialTime (hs x hx).1 (hs x hx).2).continuousAt.continuousWithinAt

private theorem strictMonoOn_radialTime {s : Set ℝ} (hs : Convex ℝ s) (hop : IsOpen s)
    (hs01 : ∀ x ∈ s, 0 < x ∧ x ≠ 1) : StrictMonoOn radialTime s := by
  refine strictMonoOn_of_hasDerivWithinAt_pos hs
    (continuousOn_radialTime fun x hx => ⟨(hs01 x hx).1.ne', (hs01 x hx).2⟩)
    (f' := fun x => 1 / (x * (x - 1) ^ 2)) (fun x hx => ?_) (fun x hx => ?_)
  · rw [hop.interior_eq] at hx
    exact (hasDerivAt_radialTime (hs01 x hx).1.ne' (hs01 x hx).2).hasDerivWithinAt
  · rw [hop.interior_eq] at hx
    have h1 : 0 < (x - 1) ^ 2 := by
      have := sub_ne_zero.mpr (hs01 x hx).2
      positivity
    exact one_div_pos.mpr (mul_pos (hs01 x hx).1 h1)

-- Every real number is a value of `radialTime` between `0` and `1`.
private theorem exists_radialTime_eq (c : ℝ) : ∃ ρ ∈ Ioo (0 : ℝ) 1, radialTime ρ = c := by
  set a : ℝ := min (1 / 2) (Real.exp (c - 2) / 2) with ha
  set b : ℝ := max (1 / 2) (1 - 1 / (|c| + 2)) with hb
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 / 2 := min_le_left _ _
  have hb1 : b < 1 := max_lt (by norm_num) (by
    have : 0 < 1 / (|c| + 2) := by positivity
    linarith)
  have hbh : 1 / 2 ≤ b := le_max_left _ _
  have hab : a ≤ b := ha1.trans hbh
  -- at `a` the value is at most `c`
  have hfa : radialTime a ≤ c := by
    have hla : Real.log a ≤ c - 2 - Real.log 2 := by
      have h := Real.log_le_log ha0 (min_le_right (1 / 2) (Real.exp (c - 2) / 2))
      rwa [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h
    have hl1 : -Real.log 2 ≤ Real.log (a - 1) := by
      have e₁ : Real.log (a - 1) = Real.log (1 - a) := by rw [← Real.log_neg_eq_log, neg_sub]
      have e₂ : -Real.log 2 = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
      rw [e₁, e₂]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hinv : -(a - 1)⁻¹ ≤ 2 := by
      rw [← inv_neg, neg_sub]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    simp only [radialTime]
    linarith
  -- at `b` the value is at least `c`
  have hfb : c ≤ radialTime b := by
    have hb0 : 0 < 1 - b := by linarith
    have hll : Real.log (b - 1) ≤ Real.log b := by
      have e₁ : Real.log (b - 1) = Real.log (1 - b) := by rw [← Real.log_neg_eq_log, neg_sub]
      rw [e₁]
      exact Real.log_le_log hb0 (by linarith)
    have hinv : |c| + 2 ≤ -(b - 1)⁻¹ := by
      rw [← inv_neg, neg_sub, le_inv_comm₀ (by positivity) hb0]
      have : 1 - 1 / (|c| + 2) ≤ b := le_max_right _ _
      rw [one_div] at this
      linarith
    have hc : c ≤ |c| := le_abs_self c
    simp only [radialTime]
    linarith
  have hcont : ContinuousOn radialTime (Icc a b) :=
    continuousOn_radialTime fun x hx => ⟨(ha0.trans_le hx.1).ne', (hx.2.trans_lt hb1).ne⟩
  obtain ⟨ρ, hρ, hρc⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
  exact ⟨ρ, ⟨ha0.trans_le hρ.1, hρ.2.trans_lt hb1⟩, hρc⟩

-- From a squared radius in `(0, 1)` the squared-radius equation has a solution for all times.
private theorem exists_inside_solution {ρ₀ : ℝ} (h0 : 0 < ρ₀) (h1 : ρ₀ < 1) :
    ∃ ρ : ℝ → ℝ, ρ 0 = ρ₀ ∧
      ∀ t, ρ t ∈ Ioo (0 : ℝ) 1 ∧ HasDerivAt ρ (2 * ρ t * (ρ t - 1) ^ 2) t := by
  have hmono : StrictMono fun x : Ioo (0 : ℝ) 1 => radialTime x := fun x y hxy =>
    strictMonoOn_radialTime (convex_Ioo 0 1) isOpen_Ioo (fun z hz => ⟨hz.1, hz.2.ne⟩) x.2 y.2 hxy
  have hsurj : Function.Surjective fun x : Ioo (0 : ℝ) 1 => radialTime x := fun c => by
    obtain ⟨ρ, hρ, hρc⟩ := exists_radialTime_eq c
    exact ⟨⟨ρ, hρ⟩, hρc⟩
  set e := StrictMono.orderIsoOfSurjective _ hmono hsurj with he
  set g : ℝ → ℝ := fun y => (e.symm y : ℝ) with hg
  have hgc : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hfg : ∀ y, radialTime (g y) = y := fun y =>
    StrictMono.orderIsoOfSurjective_self_symm_apply _ hmono hsurj y
  have hg0 : g (radialTime ρ₀) = ρ₀ := by
    have h := StrictMono.orderIsoOfSurjective_symm_apply_self _ hmono hsurj ⟨ρ₀, h0, h1⟩
    exact congrArg Subtype.val h
  refine ⟨fun t => g (radialTime ρ₀ + 2 * t), by simp [hg0], fun t => ⟨(e.symm _).2, ?_⟩⟩
  set y := radialTime ρ₀ + 2 * t with hy
  have hmem : g y ∈ Ioo (0 : ℝ) 1 := (e.symm y).2
  have hd := hasDerivAt_radialTime hmem.1.ne' hmem.2.ne
  have hne : 1 / (g y * (g y - 1) ^ 2) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero hmem.1.ne' (pow_ne_zero 2 (sub_ne_zero.mpr hmem.2.ne)))
  have hginv := HasDerivAt.of_local_left_inverse hgc.continuousAt hd hne
    (Eventually.of_forall hfg)
  have hlin : HasDerivAt (fun t : ℝ => radialTime ρ₀ + 2 * t) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_add (radialTime ρ₀)
  refine (hginv.comp t hlin).congr_deriv ?_
  rw [one_div, inv_inv]
  ring

-- From a squared radius above `1`, the squared-radius equation has a solution that reaches any
-- larger value `B` in a positive time.
private theorem exists_outside_solution {ρ₀ B : ℝ} (h1 : 1 < ρ₀) (hB : ρ₀ < B) :
    ∃ (ρ : ℝ → ℝ) (T : ℝ), 0 < T ∧ ρ 0 = ρ₀ ∧ ρ T = B ∧
      ∀ t ∈ Icc 0 T, 1 < ρ t ∧ HasDerivAt ρ (2 * ρ t * (ρ t - 1) ^ 2) t := by
  set c : ℝ := (1 + ρ₀) / 2 with hc
  set d : ℝ := B + 1 with hd
  have hc1 : 1 < c := by linarith
  have hcρ : c < ρ₀ := by linarith
  have hBd : B < d := by linarith
  have hcd : c ≤ d := by linarith
  have hsm : StrictMonoOn radialTime (Ioi 1) :=
    strictMonoOn_radialTime (convex_Ioi 1) isOpen_Ioi fun x hx =>
      ⟨lt_trans one_pos hx, (ne_of_lt hx).symm⟩
  have hsub : Icc c d ⊆ Ioi 1 := fun x hx => hc1.trans_le hx.1
  have hle : radialTime c ≤ radialTime d := hsm.monotoneOn (hsub ⟨le_rfl, hcd⟩)
    (hsub ⟨hcd, le_rfl⟩) hcd
  have hmapsto : ∀ x : Icc c d, radialTime x ∈ Icc (radialTime c) (radialTime d) := fun x =>
    ⟨hsm.monotoneOn (hsub ⟨le_rfl, hcd⟩) (hsub x.2) x.2.1,
      hsm.monotoneOn (hsub x.2) (hsub ⟨hcd, le_rfl⟩) x.2.2⟩
  set f : Icc c d → Icc (radialTime c) (radialTime d) := fun x => ⟨radialTime x, hmapsto x⟩
    with hf
  have hmono : StrictMono f := fun x y hxy => hsm (hsub x.2) (hsub y.2) hxy
  have hcont : ContinuousOn radialTime (Icc c d) :=
    continuousOn_radialTime fun x hx =>
      ⟨(lt_trans one_pos (hsub hx)).ne', (ne_of_lt (hsub hx)).symm⟩
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hcd hcont y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  set e := StrictMono.orderIsoOfSurjective f hmono hsurj with he
  set g : ℝ → ℝ := fun y => (e.symm (projIcc (radialTime c) (radialTime d) hle y) : ℝ) with hg
  have hgc : Continuous g :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  have hfg : ∀ y ∈ Icc (radialTime c) (radialTime d), radialTime (g y) = y := fun y hy =>
    (congrArg Subtype.val (StrictMono.orderIsoOfSurjective_self_symm_apply f hmono hsurj
      (projIcc (radialTime c) (radialTime d) hle y))).trans
      (congrArg Subtype.val (projIcc_of_mem hle hy))
  have hgval : ∀ x ∈ Icc c d, g (radialTime x) = x := fun x hx => by
    have hp : projIcc (radialTime c) (radialTime d) hle (radialTime x) = f ⟨x, hx⟩ :=
      projIcc_of_mem hle (hmapsto ⟨x, hx⟩)
    change ((e.symm (projIcc (radialTime c) (radialTime d) hle (radialTime x)) : Icc c d) : ℝ) = x
    rw [hp]
    exact congrArg Subtype.val
      (StrictMono.orderIsoOfSurjective_symm_apply_self f hmono hsurj ⟨x, hx⟩)
  have hρ₀mem : ρ₀ ∈ Icc c d := ⟨hcρ.le, (hB.trans hBd).le⟩
  have hBmem : B ∈ Icc c d := ⟨(hcρ.trans hB).le, hBd.le⟩
  have hT : radialTime ρ₀ < radialTime B := hsm (hsub hρ₀mem) (hsub hBmem) hB
  set T : ℝ := (radialTime B - radialTime ρ₀) / 2 with hTdef
  have hT0 : 0 < T := by rw [hTdef]; linarith
  refine ⟨fun t => g (radialTime ρ₀ + 2 * t), T, hT0, by simp [hgval ρ₀ hρ₀mem], ?_, ?_⟩
  · change g (radialTime ρ₀ + 2 * T) = B
    rw [show radialTime ρ₀ + 2 * T = radialTime B by rw [hTdef]; ring]
    exact hgval B hBmem
  · intro t ht
    set y := radialTime ρ₀ + 2 * t with hy
    -- the value `y` lies strictly inside the range of `radialTime` on `[c, d]`
    have hyc : radialTime c < y := by
      have := hsm (hsub ⟨le_rfl, hcd⟩) (hsub hρ₀mem) hcρ
      linarith [ht.1]
    have hyd : y < radialTime d := by
      have := hsm (hsub hBmem) (hsub ⟨hcd, le_rfl⟩) hBd
      have hy2 : y ≤ radialTime B := by
        have := ht.2
        rw [hTdef] at this
        rw [hy]
        linarith
      linarith
    have hgmem : g y ∈ Icc c d := (e.symm _).2
    have hg1 : 1 < g y := hsub hgmem
    have hd' := hasDerivAt_radialTime (lt_trans one_pos hg1).ne' (ne_of_lt hg1).symm
    have hne : 1 / (g y * (g y - 1) ^ 2) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero (lt_trans one_pos hg1).ne'
        (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_lt hg1).symm)))
    have hev : ∀ᶠ y' in 𝓝 y, radialTime (g y') = y' := by
      filter_upwards [Ioo_mem_nhds hyc hyd] with y' hy'
      exact hfg y' ⟨hy'.1.le, hy'.2.le⟩
    have hginv := HasDerivAt.of_local_left_inverse hgc.continuousAt hd' hne hev
    have hlin : HasDerivAt (fun t : ℝ => radialTime ρ₀ + 2 * t) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add (radialTime ρ₀)
    have h := (hginv.comp t hlin).congr_deriv
      (show _ = 2 * g y * (g y - 1) ^ 2 by rw [one_div, inv_inv]; ring)
    exact ⟨hg1, h⟩

end MathlibExt.Analysis.ODE.RadialDriftAttracting

namespace WantedExt.Dynamics.RadialDriftUnitCircle

open MathlibExt.Analysis.ODE.PlanarFlowStability (IsPeriodicOrbit)
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (circle1)
open MathlibExt.Analysis.ODE.RadialDriftAttracting

/-- **A periodic unit circle that attracts only from the inside.** Consider the real planar
system

$$x' = y + (x^2 + y^2 - 1)^2 x, \qquad y' = -x + (x^2 + y^2 - 1)^2 y,$$

and write $r = \sqrt{x^2 + y^2}$ for the distance of a point $(x, y)$ to the origin. A solution
on an interval of times $t \ge 0$ containing $0$ is a curve whose velocity at each time of the
interval is the field, one-sided at the ends of the interval.

* The unit circle $x^2 + y^2 = 1$ is a periodic orbit, traced by $(\sin t, \cos t)$.
* The origin is stationary.
* From every initial point of radius $r_0$ with $0 < r_0 < 1$ there is a solution for all
  $t \ge 0$, and every such solution spirals outward toward the circle: it is
  $(r(t) \cos(\varphi_0 - t), r(t) \sin(\varphi_0 - t))$ for some angle $\varphi_0$, with $r$
  strictly increasing and $r(t) \to 1$ as $t \to \infty$, so that its distance $|r(t) - 1|$ to
  the circle tends to $0$.
* From every initial point of radius $r_0 > 1$, every solution on an interval $[0, T]$ spirals
  outward, in the same form with $r$ strictly increasing on $[0, T]$, and the radius is
  unbounded along the solutions from that point: for every $M$ there is a solution from that
  point on some interval $[0, T]$ whose radius exceeds $M$ at time $T$.

So the circle is a limit cycle, approached from inside only, and it is not asymptotically
stable.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§8.4,
Example 8.4.2, pp. 374–375, and Figure 8.11, p. 375)][lebl2026diffyqs], which describes these
behaviors in words. The source does not prove them, and it does not give the polar form with the
angle $\varphi_0 - t$. -/
theorem unitCircle_attracts_only_from_inside :
    let r : ℝ × ℝ → ℝ := fun p => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    IsPeriodicOrbit (radialDriftField 2) univ (fun t => (Real.sin t, Real.cos t)) ∧
    range (fun t => (Real.sin t, Real.cos t)) = circle1 ∧
    radialDriftField 2 0 = 0 ∧
    (∀ p₀ : ℝ × ℝ, 0 < r p₀ → r p₀ < 1 →
      (∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧ IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Ici 0)) ∧
      ∀ γ : ℝ → ℝ × ℝ, γ 0 = p₀ → IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Ici 0) →
        StrictMonoOn (fun t => r (γ t)) (Ici 0) ∧
        Tendsto (fun t => r (γ t)) atTop (𝓝 1) ∧
        ∃ φ₀ : ℝ, ∀ t ∈ Ici (0 : ℝ),
          γ t = (r (γ t) * Real.cos (φ₀ - t), r (γ t) * Real.sin (φ₀ - t))) ∧
    (∀ p₀ : ℝ × ℝ, 1 < r p₀ →
      (∀ (T : ℝ) (γ : ℝ → ℝ × ℝ), γ 0 = p₀ →
        IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Icc 0 T) →
          StrictMonoOn (fun t => r (γ t)) (Icc 0 T) ∧
          ∃ φ₀ : ℝ, ∀ t ∈ Icc 0 T,
            γ t = (r (γ t) * Real.cos (φ₀ - t), r (γ t) * Real.sin (φ₀ - t))) ∧
      ∀ M : ℝ, ∃ T : ℝ, 0 ≤ T ∧ ∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧
        IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Icc 0 T) ∧ M < r (γ T)) := by
  intro r
  -- The squared radius of a solution has nonnegative derivative `2 ρ (ρ - 1)²`.
  have hmono : ∀ {D : Set ℝ} {γ : ℝ → ℝ × ℝ}, Convex ℝ D →
      IsIntegralCurveOn γ (fun _ => radialDriftField 2) D →
      MonotoneOn (fun t => (γ t).1 ^ 2 + (γ t).2 ^ 2) D := by
    intro D γ hD hγ
    refine monotoneOn_of_hasDerivWithinAt_nonneg hD
      (f' := fun t => 2 * ((γ t).1 ^ 2 + (γ t).2 ^ 2) * ((γ t).1 ^ 2 + (γ t).2 ^ 2 - 1) ^ 2)
      (fun t ht => (hasDerivWithinAt_normSq 2 (hγ t ht)).continuousWithinAt)
      (fun t ht => (hasDerivWithinAt_normSq 2 (hγ t (interior_subset ht))).mono interior_subset)
      (fun t _ => by positivity)
  -- It increases strictly where it avoids `0` and `1`.
  have hstrict : ∀ {D : Set ℝ} {γ : ℝ → ℝ × ℝ}, Convex ℝ D →
      IsIntegralCurveOn γ (fun _ => radialDriftField 2) D →
      (∀ t ∈ D, 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2 ∧ (γ t).1 ^ 2 + (γ t).2 ^ 2 ≠ 1) →
      StrictMonoOn (fun t => r (γ t)) D := by
    intro D γ hD hγ hρ
    have hs : StrictMonoOn (fun t => (γ t).1 ^ 2 + (γ t).2 ^ 2) D := by
      refine strictMonoOn_of_hasDerivWithinAt_pos hD
        (f' := fun t => 2 * ((γ t).1 ^ 2 + (γ t).2 ^ 2) * ((γ t).1 ^ 2 + (γ t).2 ^ 2 - 1) ^ 2)
        (fun t ht => (hasDerivWithinAt_normSq 2 (hγ t ht)).continuousWithinAt)
        (fun t ht => (hasDerivWithinAt_normSq 2 (hγ t (interior_subset ht))).mono
          interior_subset) (fun t ht => ?_)
      obtain ⟨h0, h1⟩ := hρ t (interior_subset ht)
      have : (γ t).1 ^ 2 + (γ t).2 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h1
      positivity
    exact fun s hs' t ht hst => Real.sqrt_lt_sqrt (hρ s hs').1.le (hs hs' ht hst)
  -- A solution of the squared-radius equation gives a solution of the system from `p₀`.
  have hcurve : ∀ (p₀ : ℝ × ℝ) (ρ : ℝ → ℝ) (D : Set ℝ),
      0 < p₀.1 ^ 2 + p₀.2 ^ 2 → ρ 0 = p₀.1 ^ 2 + p₀.2 ^ 2 →
      (∀ t ∈ D, 0 < ρ t ∧ HasDerivAt ρ (2 * ρ t * (ρ t - 1) ^ 2) t) →
      ∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧ IsIntegralCurveOn γ (fun _ => radialDriftField 2) D ∧
        ∀ t, r (γ t) = Real.sqrt (ρ t) := by
    intro p₀ ρ D hp₀ hρ0 hρ
    set z : ℂ := ⟨p₀.1, p₀.2⟩ with hz
    have hnorm : ‖z‖ = Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk]
      congr 1
      ring
    have hz0 : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hnorm
      exact (Real.sqrt_pos.2 hp₀).ne hnorm
    refine ⟨fun s => (Real.sqrt (ρ s) * Real.cos (Complex.arg z - s),
      Real.sqrt (ρ s) * Real.sin (Complex.arg z - s)), ?_, fun t ht => ?_, fun t => ?_⟩
    · have hs := Real.sqrt_pos.2 hp₀
      simp only [sub_zero, hρ0]
      rw [Complex.cos_arg hz0, Complex.sin_arg, hnorm]
      simp only [hz]
      refine Prod.ext ?_ ?_ <;> field_simp
    · -- the square root of `ρ` solves `R' = R (R² - 1)²`
      obtain ⟨hpos, hd⟩ := hρ t ht
      have hs : 0 < Real.sqrt (ρ t) := Real.sqrt_pos.2 hpos
      have hsq : Real.sqrt (ρ t) ^ 2 = ρ t := Real.sq_sqrt hpos.le
      have hR : HasDerivAt (fun s => Real.sqrt (ρ s))
          (Real.sqrt (ρ t) * (Real.sqrt (ρ t) ^ 2 - 1) ^ 2) t := by
        refine (hd.sqrt hpos.ne').congr_deriv ?_
        rw [div_eq_iff (by positivity), hsq]
        linear_combination (-2 * (ρ t - 1) ^ 2) * hsq
      exact (hasDerivAt_polarCurve 2 hR).hasDerivWithinAt
    · simp only [r]
      have := Real.cos_sq_add_sin_sq (Complex.arg z - t)
      rw [show (Real.sqrt (ρ t) * Real.cos (Complex.arg z - t)) ^ 2 +
          (Real.sqrt (ρ t) * Real.sin (Complex.arg z - t)) ^ 2 = Real.sqrt (ρ t) ^ 2 by
        linear_combination Real.sqrt (ρ t) ^ 2 * this]
      exact Real.sqrt_sq (Real.sqrt_nonneg _)
  refine ⟨⟨fun t => ?_, fun _ => mem_univ _, ⟨2 * Real.pi, by positivity, fun t => ?_⟩,
    ⟨Real.pi, ?_⟩⟩, ?_, by simp [radialDriftField], ?_, ?_⟩
  · -- The circle is traced by a solution.
    have h := (Real.hasDerivAt_sin t).prodMk (Real.hasDerivAt_cos t)
    convert h using 1
    simp [radialDriftField, Real.sin_sq_add_cos_sq]
  · simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · norm_num
  · -- The traced set is the unit circle.
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      simp [circle1, Real.sin_sq_add_cos_sq]
    · intro hp
      have hp' : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
      set w : ℂ := ⟨p.2, p.1⟩ with hw
      have hwn : ‖w‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, show p.2 * p.2 + p.1 * p.1 = 1 by
          linear_combination hp', Real.sqrt_one]
      have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hwn; exact zero_ne_one hwn
      refine ⟨Complex.arg w, ?_⟩
      change (Real.sin (Complex.arg w), Real.cos (Complex.arg w)) = p
      rw [Complex.sin_arg, Complex.cos_arg hw0, hwn, div_one, div_one]
  · -- Inside the circle.
    intro p₀ hr0 hr1
    have hρ0 : 0 < p₀.1 ^ 2 + p₀.2 ^ 2 := Real.sqrt_pos.1 hr0
    have hρ1 : p₀.1 ^ 2 + p₀.2 ^ 2 < 1 := by
      have h := hr1
      simp only [r] at h
      rwa [Real.sqrt_lt' one_pos, one_pow] at h
    refine ⟨?_, ?_⟩
    · obtain ⟨ρ, hρ00, hρ⟩ := exists_inside_solution hρ0 hρ1
      obtain ⟨γ, hγ0, hγ, -⟩ := hcurve p₀ ρ (Ici 0) hρ0 hρ00 fun t _ => ⟨(hρ t).1.1, (hρ t).2⟩
      exact ⟨γ, hγ0, hγ⟩
    intro γ hγ0 hγ
    set ρ : ℝ → ℝ := fun t => (γ t).1 ^ 2 + (γ t).2 ^ 2 with hρdef
    have hρ0' : ρ 0 = p₀.1 ^ 2 + p₀.2 ^ 2 := by simp [hρdef, hγ0]
    have hρmono : MonotoneOn ρ (Ici 0) := hmono (convex_Ici 0) hγ
    have hρge : ∀ t ∈ Ici (0 : ℝ), p₀.1 ^ 2 + p₀.2 ^ 2 ≤ ρ t := fun t ht => by
      have h := hρmono (mem_Ici.2 le_rfl) ht ht
      rwa [hρ0'] at h
    have hρpos : ∀ t ∈ Ici (0 : ℝ), 0 < ρ t := fun t ht => hρ0.trans_le (hρge t ht)
    -- derivative of the squared radius at a positive time
    have hderiv : ∀ t, 0 < t → HasDerivAt ρ (2 * ρ t * (ρ t - 1) ^ 2) t := fun t ht =>
      (hasDerivWithinAt_normSq 2 (hγ t ht.le)).hasDerivAt (Ici_mem_nhds ht)
    have hcont : ContinuousOn ρ (Ici 0) := fun t ht =>
      (hasDerivWithinAt_normSq 2 (hγ t ht)).continuousWithinAt
    -- The squared radius never reaches `1`: otherwise it would agree with the constant
    -- solution `1` back to time `0`.
    have hlt1 : ∀ t ∈ Ici (0 : ℝ), ρ t < 1 := by
      intro t ht
      by_contra hge
      replace hge := not_lt.mp hge
      obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc ht (hcont.mono Icc_subset_Ici_self)
        ⟨by rw [hρ0']; exact hρ1.le, hge⟩
      have hlip : LipschitzOnWith 4 (fun x : ℝ => 2 * x * (x - 1) ^ 2) (Icc 0 1) := by
        refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (f' := fun x => 2 * (x - 1) ^ 2 + 4 * x * (x - 1)) (fun x _ => ?_) (fun x hx => ?_)
        · have h₁ : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
            simpa using (hasDerivAt_id x).const_mul 2
          have h₂ : HasDerivAt (fun y : ℝ => (y - 1) ^ 2) (2 * (x - 1)) x := by
            simpa using ((hasDerivAt_id x).sub_const 1).fun_pow 2
          exact (h₁.mul h₂).hasDerivWithinAt.congr_deriv (by ring)
        · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat, abs_le]
          constructor <;> nlinarith [hx.1, hx.2]
      have heq := ODE_solution_unique_of_mem_Icc_left (v := fun _ x => 2 * x * (x - 1) ^ 2)
        (s := fun _ => Icc (0 : ℝ) 1) (K := 4) (f := ρ) (g := fun _ => 1) (a := 0) (b := s)
        (fun _ _ => hlip) (hcont.mono Icc_subset_Ici_self)
        (fun u hu => (hderiv u hu.1).hasDerivWithinAt)
        (fun u hu => ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),
          (hρmono (le_of_lt hu.1) hs.1 hu.2).trans hs1.le⟩)
        continuousOn_const (fun u _ => by simpa using (hasDerivWithinAt_const u (Iic u) (1 : ℝ)))
        (fun _ _ => ⟨zero_le_one, le_rfl⟩) hs1
      have h0 : ρ 0 = 1 := heq ⟨le_rfl, hs.1⟩
      rw [hρ0'] at h0
      linarith
    have hρne : ∀ t ∈ Ici (0 : ℝ), 0 < ρ t ∧ ρ t ≠ 1 := fun t ht =>
      ⟨hρpos t ht, (hlt1 t ht).ne⟩
    refine ⟨hstrict (convex_Ici 0) hγ hρne, ?_, ?_⟩
    · -- The squared radius increases to its supremum, which is `1`.
      set f : ℝ → ℝ := fun t => ρ (max t 0) with hf
      have hfmono : Monotone f := fun s t hst =>
        hρmono (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
      have hbdd : BddAbove (range f) :=
        ⟨1, by rintro _ ⟨t, rfl⟩; exact (hlt1 _ (le_max_right t 0)).le⟩
      have hlim := tendsto_atTop_ciSup hfmono hbdd
      set L := ⨆ t, f t with hL
      have hfL : ∀ t, f t ≤ L := fun t => le_ciSup hbdd t
      have hL1 : L ≤ 1 := ciSup_le fun t => (hlt1 _ (le_max_right t 0)).le
      have hLeq : L = 1 := by
        by_contra hne
        have hLlt : L < 1 := lt_of_le_of_ne hL1 hne
        set δ : ℝ := 2 * (p₀.1 ^ 2 + p₀.2 ^ 2) * (1 - L) ^ 2 with hδ
        have hδpos : 0 < δ := by
          have : 1 - L ≠ 0 := sub_ne_zero.mpr (ne_of_gt hLlt)
          positivity
        set t : ℝ := 2 / δ with ht
        have ht0 : 0 < t := by positivity
        obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope ρ ht0 (hcont.mono Icc_subset_Ici_self)
          (fun x hx => (hderiv x hx.1).differentiableAt.differentiableWithinAt)
        rw [(hderiv c hc.1).deriv] at hcd
        have hρc : ρ c ≤ L := by simpa [hf, max_eq_left hc.1.le] using hfL c
        have hρcge := hρge c hc.1.le
        have hgap : 1 - L ≤ 1 - ρ c := by linarith
        have hbound : δ ≤ 2 * ρ c * (ρ c - 1) ^ 2 := by
          have h1 : (1 - L) ^ 2 ≤ (ρ c - 1) ^ 2 := by
            have : 0 ≤ 1 - L := by linarith
            nlinarith
          have h2 : 0 ≤ (1 - L) ^ 2 := sq_nonneg _
          rw [hδ]
          have h3 : 0 < p₀.1 ^ 2 + p₀.2 ^ 2 := hρ0
          calc 2 * (p₀.1 ^ 2 + p₀.2 ^ 2) * (1 - L) ^ 2
              ≤ 2 * ρ c * (1 - L) ^ 2 := by gcongr
            _ ≤ 2 * ρ c * (ρ c - 1) ^ 2 := by
              have := hρpos c hc.1.le
              gcongr
        have hslope : δ ≤ (ρ t - ρ 0) / (t - 0) := hcd ▸ hbound
        rw [sub_zero, le_div_iff₀ ht0] at hslope
        have hδt : δ * t = 2 := by
          rw [ht]
          field_simp [hδpos.ne']
        have hρt : ρ t ≤ L := by simpa [hf, max_eq_left ht0.le] using hfL t
        rw [hρ0'] at hslope
        linarith
      have hρlim : Tendsto ρ atTop (𝓝 1) := by
        rw [← hLeq]
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        simp [hf, max_eq_left ht]
      have h := (Real.continuous_sqrt.tendsto 1).comp hρlim
      rw [Real.sqrt_one] at h
      exact h
    · -- Polar form.
      refine ⟨Complex.arg ⟨p₀.1, p₀.2⟩, fun t ht => ?_⟩
      have h := eq_polar 2 (hγ.mono Icc_subset_Ici_self) (fun u hu => hρpos u hu.1) t
        ⟨ht, le_rfl⟩
      rw [hγ0] at h
      exact h
  · -- Outside the circle.
    intro p₀ hr1
    have hρ1 : 1 < p₀.1 ^ 2 + p₀.2 ^ 2 := by
      have h := hr1
      simp only [r] at h
      rwa [Real.lt_sqrt zero_le_one, one_pow] at h
    refine ⟨fun T γ hγ0 hγ => ?_, fun M => ?_⟩
    · have hρmono := hmono (convex_Icc 0 T) hγ
      have hρgt : ∀ t ∈ Icc 0 T, 1 < (γ t).1 ^ 2 + (γ t).2 ^ 2 := by
        intro t ht
        have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
        have h := hρmono h0 ht ht.1
        simp only [hγ0] at h
        linarith
      refine ⟨hstrict (convex_Icc 0 T) hγ fun t ht =>
        ⟨lt_trans one_pos (hρgt t ht), (ne_of_lt (hρgt t ht)).symm⟩,
        Complex.arg ⟨p₀.1, p₀.2⟩, fun t ht => ?_⟩
      have h := eq_polar 2 hγ (fun u hu => lt_trans one_pos (hρgt u hu)) t ht
      rw [hγ0] at h
      exact h
    · set B : ℝ := p₀.1 ^ 2 + p₀.2 ^ 2 + M ^ 2 + 1 with hB
      have hBgt : p₀.1 ^ 2 + p₀.2 ^ 2 < B := by rw [hB]; nlinarith [sq_nonneg M]
      obtain ⟨ρ, T, hT0, hρ0, hρT, hρ⟩ := exists_outside_solution hρ1 hBgt
      obtain ⟨γ, hγ0, hγ, hrγ⟩ := hcurve p₀ ρ (Icc 0 T) (by linarith) hρ0
        fun t ht => ⟨lt_trans one_pos (hρ t ht).1, (hρ t ht).2⟩
      refine ⟨T, hT0.le, γ, hγ0, hγ, ?_⟩
      rw [hrγ, hρT]
      calc M ≤ |M| := le_abs_self M
        _ = Real.sqrt (M ^ 2) := (Real.sqrt_sq_eq_abs M).symm
        _ < Real.sqrt B := Real.sqrt_lt_sqrt (sq_nonneg M) (by rw [hB]; linarith)

end WantedExt.Dynamics.RadialDriftUnitCircle
