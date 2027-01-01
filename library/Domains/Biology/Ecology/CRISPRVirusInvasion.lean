/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Complex.Exponential

import Domains.Biology.Dynamics.Logistic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Virus invasion in a CRISPR immune-host model

`WantedExt.Biology.CRISPRVirusInvasionWanted.State`,
`WantedExt.Biology.CRISPRVirusInvasionWanted.biologicalStates` and
`WantedExt.Biology.CRISPRVirusInvasionWanted.field` describe Model (1).
`WantedExt.Biology.CRISPRVirusInvasionWanted.IsSolutionOn`,
`WantedExt.Biology.CRISPRVirusInvasionWanted.IsLyapunovStable` and
`WantedExt.Biology.CRISPRVirusInvasionWanted.IsAsymptoticallyStable` express solutions and
stability relative to the nonnegative orthant.

## Main results

* `WantedExt.Biology.CRISPRVirusInvasionWanted.equilibrium_classification` states the
  equilibria and their strict virus-invasion thresholds.

For `a ≥ 0` the origin is an equilibrium and is Lyapunov unstable. For `a > 0` the
sensitive-host-only equilibrium `(0, 1 / a, 0)` exists. Under `l, e, d, M ≥ 0`, `b > 0`,
`0 ≤ s < 1`, and constant immunity `p₀` with `s ≤ p₀ ≤ 1` or immunity
`p(z) = (1 - s) * exp(-k * z) + s` with `k > 0`, that equilibrium is asymptotically stable
when `l > 0` and `M < (d * a + b * s) / (b * (1 - s))`, and is Lyapunov unstable for the
reverse strict inequality. No classification is asserted at equality.

The origin stays fixed. Some solutions starting arbitrarily close to it on the positive
sensitive-host axis leave a fixed neighbourhood. The proof uses the existing logistic solution
for positive crowding and an exponential solution for zero crowding. Below the invasion threshold,
a triangular Jacobian gives a global solution and exponential decay; boundary signs preserve
the orthant, and finite-interval uniqueness transfers the estimate to every tested solution.
Above the threshold, a maximal solution starting with a positive viral density would grow
exponentially if stability kept it near the equilibrium.

## Private proof declarations

* `WantedExt.Biology.CRISPRVirusInvasionWanted.field_sensitive`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.sensitive_solution`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.sensitive_dist`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.origin_unstable`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.immunity_contDiff`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.field_boundary_nonneg`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.invasion_exponent_sign`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.coordinates`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.coordinates_apply`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.coordinates_symm`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.coordinateField`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.coordinateField_contDiff`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.jacobian`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.jacobian_lower`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.coordinates_norm`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.coordinateField_deriv`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.coordinates_dist`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.curve_unique`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.below_stable`
* `WantedExt.Biology.CRISPRVirusInvasionWanted.above_unstable`

## References

F. S. Berezovskaya, Y. I. Wolf, E. V. Koonin and G. P. Karev,
"Pseudo-chaotic oscillations in CRISPR-virus coevolution predicted by bifurcation analysis",
Biology Direct 9:13 (2014), Model (1), immunity function (3), and Statement 1,
https://doi.org/10.1186/1745-6150-9-13.
-/

@[expose] public section

namespace WantedExt.Biology.CRISPRVirusInvasionWanted

open Filter Topology

/-- A state `(x, y, z) ∈ ℝ³`: the densities `x` of immune hosts, `y` of sensitive hosts and `z`
of viruses, in that order. -/
abbrev State := ℝ × ℝ × ℝ

/-- The biological state space `{(x, y, z) ∈ ℝ³ : x ≥ 0, y ≥ 0, z ≥ 0}`: all three densities
are nonnegative. -/
def biologicalStates : Set State :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2}

/-- The vector field of Model (1) at `(x, y, z)`, with immune-host immunity `p` evaluated at the
virus density `z`:
`ẋ = x (1 - l - a (x + y)) - b x z (1 - p(z)) + e s y z`,
`ẏ = y + l x - a y (x + y) - b y z (1 - s) - e s y z`,
`ż = z (-d + b M (x (1 - p(z)) + y (1 - s)) - b (x p(z) + y s))`,
for crowding coefficient `a`, encounter rate `b`, virus death rate `d`, immunity acquisition rate
`e`, immunity decay rate `l`, burst size `M` and innate immunity `s`. -/
noncomputable def field (a b d e l M s : ℝ) (p : ℝ → ℝ) (q : State) : State :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2
  (x * (1 - l - a * (x + y)) - b * x * z * (1 - p z) + e * s * y * z,
    y + l * x - a * y * (x + y) - b * y * z * (1 - s) - e * s * y * z,
    z * (-d + b * M * (x * (1 - p z) + y * (1 - s)) - b * (x * p z + y * s)))

/-- `q` is a solution of `q' = F(q)` on the time set `I` (an integral curve of `F` on `I`) and
`q(t)` lies in the biological state space for every `t ∈ I`. -/
def IsSolutionOn (F : State → State) (q : ℝ → State) (I : Set ℝ) : Prop :=
  IsIntegralCurveOn q (fun _ => F) I ∧ ∀ t ∈ I, q t ∈ biologicalStates

/-- Lyapunov stability of `q₀` relative to the nonnegative orthant, tested on every finite
forward solution interval: for every `ε > 0` there is `δ > 0` such that, for every `T ≥ 0` and
every solution `q` on `[0, T]` that stays in the orthant with `d(q(0), q₀) < δ`, we have
`d(q(t), q₀) < ε` for all `t ∈ [0, T]`, where `d` is the maximum of the coordinate distances. -/
def IsLyapunovStable (F : State → State) (q₀ : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ T : ℝ, 0 ≤ T → ∀ q : ℝ → State,
    IsSolutionOn F q (Set.Icc 0 T) → dist (q 0) q₀ < δ →
      ∀ t ∈ Set.Icc 0 T, dist (q t) q₀ < ε

/-- Asymptotic stability of `q₀` relative to the nonnegative orthant: `q₀` lies in the orthant,
`F(q₀) = 0`, `q₀` is Lyapunov stable, and there is `δ > 0` such that every initial state `u` in
the orthant with `d(u, q₀) < δ` (`d` the maximum of the coordinate distances) has at least one
solution on `[0, ∞)` staying in the orthant, and every such solution tends to `q₀` as `t → ∞`. -/
def IsAsymptoticallyStable (F : State → State) (q₀ : State) : Prop :=
  q₀ ∈ biologicalStates ∧ F q₀ = 0 ∧ IsLyapunovStable F q₀ ∧
    ∃ δ > 0, ∀ u ∈ biologicalStates, dist u q₀ < δ →
      (∃ q : ℝ → State, q 0 = u ∧ IsSolutionOn F q (Set.Ici 0)) ∧
      ∀ q : ℝ → State, q 0 = u → IsSolutionOn F q (Set.Ici 0) →
        Tendsto q atTop (𝓝 q₀)

private lemma field_sensitive (a b d e l M s : ℝ) (p : ℝ → ℝ) (y : ℝ) :
    field a b d e l M s p (0, y, 0) = (0, y * (1 - a * y), 0) := by
  simp only [field, zero_mul, mul_zero, zero_add, add_zero, sub_zero]
  congr 2
  ring

private lemma sensitive_solution (a b d e l M s : ℝ) (p : ℝ → ℝ)
    (y : ℝ → ℝ) (hy : ∀ t, 0 ≤ t → HasDerivAt y (y t * (1 - a * y t)) t)
    (hn : ∀ t, 0 ≤ t → 0 ≤ y t) (T : ℝ) :
    IsSolutionOn (field a b d e l M s p) (fun t => (0, y t, 0)) (Set.Icc 0 T) := by
  constructor
  · intro t ht
    change HasDerivWithinAt (fun t => ((0, y t, 0) : State))
      (field a b d e l M s p (0, y t, 0)) (Set.Icc 0 T) t
    rw [field_sensitive]
    exact ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((hy t ht.1).prodMk (hasDerivAt_const t (0 : ℝ)))).hasDerivWithinAt
  · intro t ht
    exact ⟨le_rfl, hn t ht.1, le_rfl⟩

private lemma sensitive_dist (y : ℝ) (hy : 0 ≤ y) :
    dist ((0, y, 0) : State) 0 = y := by
  simp [abs_of_nonneg hy, max_eq_right hy, max_eq_left hy]

private lemma origin_unstable (a b d e l M s : ℝ) (p : ℝ → ℝ) (ha : 0 ≤ a) :
    ¬ IsLyapunovStable (field a b d e l M s p) 0 := by
  intro hstable
  by_cases hzero : a = 0
  · obtain ⟨δ, hδ, hstay⟩ := hstable 1 zero_lt_one
    let u := δ / 2
    have hu : 0 < u := by dsimp [u]; linarith
    let y := fun t : ℝ => u * Real.exp t
    have hy0 : y 0 = u := by simp [y]
    have hyn : ∀ t, 0 ≤ y t := fun t => (mul_pos hu (Real.exp_pos t)).le
    have hyd : ∀ t, 0 ≤ t → HasDerivAt y (y t * (1 - a * y t)) t := by
      intro t _
      simpa [y, hzero] using (Real.hasDerivAt_exp t).const_mul u
    have hlim : Tendsto y atTop atTop := Real.tendsto_exp_atTop.const_mul_atTop hu
    obtain ⟨T, hlarge, hT⟩ :=
      ((hlim.eventually (eventually_gt_atTop 1)).and (eventually_ge_atTop 0)).exists
    have hsmall : dist ((0, y 0, 0) : State) 0 < δ := by
      rw [sensitive_dist _ (hyn 0), hy0]
      dsimp [u]
      linarith
    have hbound := hstay T hT (fun t => (0, y t, 0))
      (sensitive_solution a b d e l M s p y hyd (fun t _ => hyn t) T) hsmall T ⟨hT, le_rfl⟩
    rw [sensitive_dist _ (hyn T)] at hbound
    exact (not_lt_of_ge hlarge.le) hbound
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
    let K := 1 / a
    have hK : 0 < K := one_div_pos.mpr hapos
    obtain ⟨δ, hδ, hstay⟩ := hstable (K / 2) (by positivity)
    let u := δ / 2
    have hu : 0 < u := by dsimp [u]; linarith
    let y := MathlibExt.Biology.Dynamics.Logistic.logistic 1 K u
    have hy0 : y 0 = u := MathlibExt.Biology.Dynamics.Logistic.logistic_zero u hK.ne'
    have hden : ∀ t, 0 ≤ t → 0 < K + u * (Real.exp (1 * t) - 1) := by
      intro t ht
      exact MathlibExt.Biology.Dynamics.Logistic.logistic_denom_pos hK hu
        (Or.inl (by simpa using ht))
    have hyn : ∀ t, 0 ≤ t → 0 ≤ y t := by
      intro t ht
      exact (div_pos (mul_pos (mul_pos hK hu) (Real.exp_pos _)) (hden t ht)).le
    have hyd : ∀ t, 0 ≤ t → HasDerivAt y (y t * (1 - a * y t)) t := by
      intro t ht
      simpa [y, K, div_div, mul_comm] using
        MathlibExt.Biology.Dynamics.Logistic.hasDerivAt_logistic hK.ne' (hden t ht).ne'
    have hlim : Tendsto y atTop (𝓝 K) :=
      MathlibExt.Biology.Dynamics.Logistic.tendsto_logistic_atTop zero_lt_one hu
    obtain ⟨T, hlarge, hT⟩ :=
      ((hlim.eventually (eventually_gt_nhds (by linarith : K / 2 < K))).and
        (eventually_ge_atTop 0)).exists
    have hsmall : dist ((0, y 0, 0) : State) 0 < δ := by
      rw [sensitive_dist _ (hyn 0 le_rfl), hy0]
      dsimp [u]
      linarith
    have hbound := hstay T hT (fun t => (0, y t, 0))
      (sensitive_solution a b d e l M s p y hyd hyn T) hsmall T ⟨hT, le_rfl⟩
    rw [sensitive_dist _ (hyn T hT)] at hbound
    exact (not_lt_of_ge hlarge.le) hbound

private lemma immunity_contDiff (s : ℝ) (p : ℝ → ℝ)
    (hp : (∃ p₀ : ℝ, s ≤ p₀ ∧ p₀ ≤ 1 ∧ p = fun _ => p₀) ∨
      (∃ k : ℝ, 0 < k ∧ p = fun z => (1 - s) * Real.exp (-k * z) + s)) :
    ContDiff ℝ 1 p := by
  rcases hp with ⟨p₀, _, _, rfl⟩ | ⟨k, _, rfl⟩
  · exact contDiff_const
  · fun_prop

private lemma field_boundary_nonneg (a b d e l M s : ℝ) (p : ℝ → ℝ)
    (hl : 0 ≤ l) (he : 0 ≤ e) (hs : 0 ≤ s) (q : State) (hq : q ∈ biologicalStates) :
    (q.1 = 0 → 0 ≤ (field a b d e l M s p q).1) ∧
    (q.2.1 = 0 → 0 ≤ (field a b d e l M s p q).2.1) ∧
    (q.2.2 = 0 → 0 ≤ (field a b d e l M s p q).2.2) := by
  rcases q with ⟨x, y, z⟩
  rcases hq with ⟨hx, hy, hz⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    change x = 0 at h
    simp only [field, h, zero_mul, mul_zero, sub_zero, zero_add]
    exact mul_nonneg (mul_nonneg (mul_nonneg he hs) hy) hz
  · intro h
    change y = 0 at h
    simp only [field, h, zero_mul, mul_zero, zero_add, sub_zero]
    exact mul_nonneg hl hx
  · intro h
    change z = 0 at h
    simp [field, h]

private lemma invasion_exponent_sign (a b d M s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : s < 1) :
    (-d + b * M * ((1 / a) * (1 - s)) - b * ((1 / a) * s) < 0 ↔
      M < (d * a + b * s) / (b * (1 - s))) ∧
    (0 < -d + b * M * ((1 / a) * (1 - s)) - b * ((1 / a) * s) ↔
      (d * a + b * s) / (b * (1 - s)) < M) := by
  have hden : 0 < b * (1 - s) := mul_pos hb (sub_pos.mpr hs)
  have hid : a * (-d + b * M * ((1 / a) * (1 - s)) - b * ((1 / a) * s)) =
      M * (b * (1 - s)) - (d * a + b * s) := by
    field_simp
    ring
  constructor
  · rw [lt_div_iff₀ hden]
    constructor
    · intro h
      have hm := mul_neg_of_pos_of_neg ha h
      rw [hid] at hm
      linarith
    · intro h
      by_contra hn
      have hm := mul_nonneg ha.le (le_of_not_gt hn)
      rw [hid] at hm
      linarith
  · rw [div_lt_iff₀ hden]
    constructor
    · intro h
      have hm := mul_pos ha h
      rw [hid] at hm
      linarith
    · intro h
      by_contra hn
      have hm := mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hn)
      rw [hid] at hm
      linarith

private noncomputable def coordinates : (Fin 3 → ℝ) ≃L[ℝ] State :=
  ((Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ)).symm.trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.finTwoArrow ℝ ℝ))).trans
    ((ContinuousLinearEquiv.prodComm ℝ ℝ (ℝ × ℝ)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ))

private lemma coordinates_apply (v : Fin 3 → ℝ) : coordinates v = (v 1, v 2, v 0) := rfl

private lemma coordinates_symm (q : State) : coordinates.symm q = ![q.2.2, q.1, q.2.1] := rfl

private noncomputable def coordinateField (a b d e l M s : ℝ) (p : ℝ → ℝ)
    (v : Fin 3 → ℝ) : Fin 3 → ℝ := coordinates.symm (field a b d e l M s p (coordinates v))

private lemma coordinateField_contDiff (a b d e l M s : ℝ) (p : ℝ → ℝ)
    (hp : ContDiff ℝ 1 p) : ContDiff ℝ 1 (coordinateField a b d e l M s p) := by
  unfold coordinateField
  simp only [coordinates_apply, coordinates_symm, field]
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun v : Fin 3 → ℝ =>
      v 0 * (-d + b * M * (v 1 * (1 - p (v 0)) + v 2 * (1 - s)) -
        b * (v 1 * p (v 0) + v 2 * s)))
    fun_prop
  · change ContDiff ℝ 1 (fun v : Fin 3 → ℝ =>
      v 1 * (1 - l - a * (v 1 + v 2)) - b * v 1 * v 0 * (1 - p (v 0)) +
        e * s * v 2 * v 0)
    fun_prop
  · change ContDiff ℝ 1 (fun v : Fin 3 → ℝ =>
      v 2 + l * v 1 - a * v 2 * (v 1 + v 2) - b * v 2 * v 0 * (1 - s) -
        e * s * v 2 * v 0)
    fun_prop

private noncomputable def jacobian (a b d e l M s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-d + b * M * (1 / a * (1 - s)) - b * (1 / a * s), 0, 0;
     e * s * (1 / a), -l, 0;
     -(b * (1 - s) + e * s) * (1 / a), l - 1, -1]

private lemma jacobian_lower (a b d e l M s : ℝ) : (jacobian a b d e l M s).IsLowerTriangular := by
  intro i j h
  change i < j at h
  fin_cases i <;> fin_cases j <;> simp_all [jacobian]


private lemma coordinates_norm (v : Fin 3 → ℝ) : ‖coordinates v‖ = ‖v‖ := by
  rw [coordinates_apply, Prod.norm_def, Prod.norm_def]
  apply le_antisymm
  · exact max_le (norm_le_pi_norm v 1) (max_le (norm_le_pi_norm v 2) (norm_le_pi_norm v 0))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)

private lemma coordinateField_deriv (a b d e l M s : ℝ) (p : ℝ → ℝ)
    (ha : a ≠ 0) (hp : ContDiff ℝ 1 p) :
    HasFDerivAt (coordinateField a b d e l M s p)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian a b d e l M s)))
      ![0, 0, 1 / a] := by
  let u : Fin 3 → ℝ := ![0, 0, 1 / a]
  have hz : HasFDerivAt (fun v : Fin 3 → ℝ => v 0) (ContinuousLinearMap.proj 0) u :=
    ((ContinuousLinearMap.proj 0) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hx : HasFDerivAt (fun v : Fin 3 → ℝ => v 1) (ContinuousLinearMap.proj 1) u :=
    ((ContinuousLinearMap.proj 1) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hy : HasFDerivAt (fun v : Fin 3 → ℝ => v 2) (ContinuousLinearMap.proj 2) u :=
    ((ContinuousLinearMap.proj 2) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hpc : Differentiable ℝ p := hp.differentiable one_ne_zero
  have h1 : DifferentiableAt ℝ (fun v : Fin 3 → ℝ => 1 - l - a * (v 1 + v 2)) u := by fun_prop
  have h2 : DifferentiableAt ℝ (fun v : Fin 3 → ℝ => 1 - p (v 0)) u := by fun_prop
  have h3 : DifferentiableAt ℝ (fun v : Fin 3 → ℝ =>
    -d + b * M * (v 1 * (1 - p (v 0)) + v 2 * (1 - s)) -
      b * (v 1 * p (v 0) + v 2 * s)) u := by fun_prop
  have hrowz := hz.mul h3.hasFDerivAt
  have hrowx := ((hx.mul h1.hasFDerivAt).sub
    (((hx.mul hz).mul h2.hasFDerivAt).const_mul b)).add ((hy.mul hz).const_mul (e * s))
  have hrowy := ((hy.add (hx.const_mul l)).sub ((hy.mul (hx.add hy)).const_mul a)).sub
    ((hy.mul hz).const_mul (b * (1 - s) + e * s))
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · convert hrowz using 1
    · funext v; simp [coordinateField, coordinates_apply, coordinates_symm, field]
    · ext v
      simp [u, jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ]
  · convert hrowx using 1
    · funext v; simp [coordinateField, coordinates_apply, coordinates_symm, field]; ring
    · ext v
      simp [u, jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ, ha]
      ring
  · convert hrowy using 1
    · funext v; simp [coordinateField, coordinates_apply, coordinates_symm, field]; ring
    · ext v
      simp [u, jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_succ, ha]
      ring

private lemma coordinates_dist (v w : Fin 3 → ℝ) :
    dist (coordinates v) (coordinates w) = dist v w := by
  rw [dist_eq_norm, ← coordinates.map_sub, coordinates_norm, dist_eq_norm]

private lemma curve_unique (F : State → State) (hF : ContDiff ℝ 1 F)
    (q r : ℝ → State) (T : ℝ)
    (hq : IsIntegralCurveOn q (fun _ => F) (Set.Icc 0 T))
    (hr : IsIntegralCurveOn r (fun _ => F) (Set.Icc 0 T)) (h0 : q 0 = r 0) :
    Set.EqOn q r (Set.Icc 0 T) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hq.continuousOn.prodMk hr.continuousOn)
  obtain ⟨L, hL⟩ := hF.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : State) R)
  have hqR : ∀ t ∈ Set.Ico 0 T, q t ∈ Metric.closedBall (0 : State) R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_left _ _).trans
      (by simpa only [Prod.norm_def] using hR t (Set.Ico_subset_Icc_self ht))
  have hrR : ∀ t ∈ Set.Ico 0 T, r t ∈ Metric.closedBall (0 : State) R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_right _ _).trans
      (by simpa only [Prod.norm_def] using hR t (Set.Ico_subset_Icc_self ht))
  have hd (c : ℝ → State) (hc : IsIntegralCurveOn c (fun _ => F) (Set.Icc 0 T))
      (t : ℝ) (ht : t ∈ Set.Ico 0 T) : HasDerivWithinAt c (F (c t)) (Set.Ici t) t :=
    (hc t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Set.Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hL) hq.continuousOn (hd q hq) hqR
    hr.continuousOn (hd r hr) hrR h0

private lemma below_stable (a b d e l M s : ℝ) (p : ℝ → ℝ) (ha : 0 < a) (hl : 0 < l)
    (hp : ContDiff ℝ 1 p)
    (hbd : ∀ q ∈ biologicalStates,
      (q.1 = 0 → 0 ≤ (field a b d e l M s p q).1) ∧
      (q.2.1 = 0 → 0 ≤ (field a b d e l M s p q).2.1) ∧
      (q.2.2 = 0 → 0 ≤ (field a b d e l M s p q).2.2))
    (hneg : -d + b * M * (1 / a * (1 - s)) - b * (1 / a * s) < 0) :
    IsAsymptoticallyStable (field a b d e l M s p) (0, 1 / a, 0) := by
  let F := field a b d e l M s p
  let A : State := (0, 1 / a, 0)
  let f := coordinateField a b d e l M s p
  let vstar : Fin 3 → ℝ := ![0, 0, 1 / a]
  have hC : ContDiff ℝ 1 F := by dsimp [F]; unfold field; fun_prop
  have hCf : ContDiff ℝ 1 f := coordinateField_contDiff a b d e l M s p hp
  have hE : f vstar = 0 := by
    ext i
    fin_cases i <;>
      simp [f, vstar, coordinateField, coordinates_apply, coordinates_symm, field, ha.ne']
  have hJ : (jacobian a b d e l M s).IsHurwitz := by
    apply (jacobian_lower a b d e l M s).isHurwitz_iff.mpr
    intro i
    fin_cases i
    · exact hneg
    · simpa [jacobian] using neg_neg_of_pos hl
    · norm_num [jacobian]
  obtain ⟨δ, C, α, hδ, hCpos, hα, hdec⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
      hE (coordinateField_deriv a b d e l M s p ha.ne' hp) hJ hCf.contDiffAt
  have hAv : coordinates vstar = A := rfl
  have hdist (u : State) : ‖coordinates.symm u - vstar‖ = dist u A := by
    rw [← dist_eq_norm, ← coordinates_dist, coordinates.apply_symm_apply, hAv]
  have hbf : ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∀ i, v i = 0 → 0 ≤ f v i := by
    intro v hv i hi
    have hb := hbd (coordinates v) ⟨hv 1, hv 2, hv 0⟩
    fin_cases i
    · exact hb.2.2 hi
    · exact hb.1 hi
    · exact hb.2.1 hi
  have hsol : ∀ u ∈ biologicalStates, dist u A < δ →
      ∃ g : ℝ → State, g 0 = u ∧
        (∀ t, 0 ≤ t → HasDerivAt g (F (g t)) t) ∧
        (∀ t, 0 ≤ t → g t ∈ biologicalStates) ∧
        ∀ t, 0 ≤ t → dist (g t) A ≤ C * Real.exp (-(α * t)) * dist u A := by
    intro u hu hnear
    obtain ⟨⟨x, hx0, hxd⟩, hxdec⟩ := hdec (coordinates.symm u) (by rwa [hdist])
    have hxnon := MetaMathlibExt.orthant_invariant_of_boundary_nonneg hCf.locallyLipschitz hbf
      (convex_Ici 0) (fun t ht => hxd t ht) (Set.self_mem_Ici) (by
        rw [hx0, coordinates_symm]
        intro i; fin_cases i
        · exact hu.2.2
        · exact hu.1
        · exact hu.2.1)
    refine ⟨fun t => coordinates (x t), by simp [hx0], ?_, ?_, ?_⟩
    · intro t ht
      change HasDerivAt (coordinates ∘ x) (F (coordinates (x t))) t
      have hh := coordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hxd t ht)
      exact hh.congr_deriv (by simp [F, f, coordinateField])
    · intro t ht
      exact ⟨hxnon t ht ht 1, hxnon t ht ht 2, hxnon t ht ht 0⟩
    · intro t ht
      calc dist (coordinates (x t)) A = ‖x t - vstar‖ := by
            rw [← hAv, coordinates_dist, dist_eq_norm]
        _ ≤ C * Real.exp (-(α * t)) * dist u A := by
            simpa [hdist] using hxdec x hxd hx0 t ht
  have heq (q g : ℝ → State) (T : ℝ)
      (hq : IsIntegralCurveOn q (fun _ => F) (Set.Icc 0 T))
      (hg : ∀ t, 0 ≤ t → HasDerivAt g (F (g t)) t) (h0 : q 0 = g 0) :
      Set.EqOn q g (Set.Icc 0 T) :=
    curve_unique F hC q g T hq (fun t ht => (hg t ht.1).hasDerivWithinAt) h0
  refine ⟨⟨le_rfl, (one_div_pos.mpr ha).le, le_rfl⟩, ?_, ?_, δ, hδ, ?_⟩
  · simp [field, ha.ne']
  · intro ε hε
    refine ⟨min δ (ε / (C + 1)), by positivity, ?_⟩
    intro T hT q hq hnear t ht
    obtain ⟨g, hg0, hgd, hgn, hgb⟩ := hsol (q 0) (hq.2 0 ⟨le_rfl, hT⟩)
      (hnear.trans_le (min_le_left _ _))
    have hsmall := hnear.trans_le (min_le_right _ _)
    change dist (q 0) A < ε / (C + 1) at hsmall
    rw [lt_div_iff₀ (by linarith : 0 < C + 1)] at hsmall
    have hqg := heq q g T hq.1 hgd hg0.symm
    calc dist (q t) A = dist (g t) A := by rw [hqg ht]
      _ ≤ C * Real.exp (-(α * t)) * dist (q 0) A := hgb t ht.1
      _ ≤ C * dist (q 0) A := by
        have hexp : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp hCpos.le) (dist_nonneg (x := q 0) (y := A))
      _ < ε := by nlinarith [dist_nonneg (x := q 0) (y := A)]
  · intro u hu hnear
    obtain ⟨g, hg0, hgd, hgn, hgb⟩ := hsol u hu hnear
    refine ⟨⟨g, hg0, fun t ht => (hgd t ht).hasDerivWithinAt, fun t ht => hgn t ht⟩, ?_⟩
    intro q hq0 hq
    have hlim : Tendsto (fun t => C * Real.exp (-(α * t)) * dist u A) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hα)).const_mul C).mul_const (dist u A)
    have hg : Tendsto g atTop (𝓝 A) := by
      rw [tendsto_iff_dist_tendsto_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
      filter_upwards [eventually_ge_atTop 0] with t ht using hgb t ht
    have hqg : q =ᶠ[atTop] g := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact heq q g t (hq.1.mono Set.Icc_subset_Ici_self) hgd (hq0.trans hg0.symm) ⟨ht, le_rfl⟩
    exact hg.congr' hqg.symm

private lemma above_unstable (a b d e l M s : ℝ) (p : ℝ → ℝ) (ha : 0 < a)
    (hp : ContDiff ℝ 1 p)
    (hbd : ∀ q ∈ biologicalStates,
      (q.1 = 0 → 0 ≤ (field a b d e l M s p q).1) ∧
      (q.2.1 = 0 → 0 ≤ (field a b d e l M s p q).2.1) ∧
      (q.2.2 = 0 → 0 ≤ (field a b d e l M s p q).2.2))
    (hpos : 0 < -d + b * M * (1 / a * (1 - s)) - b * (1 / a * s)) :
    ¬ IsLyapunovStable (field a b d e l M s p) (0, 1 / a, 0) := by
  intro hstable
  let F := field a b d e l M s p
  let A : State := (0, 1 / a, 0)
  let f := coordinateField a b d e l M s p
  let vstar : Fin 3 → ℝ := ![0, 0, 1 / a]
  let growth := fun q : State =>
    -d + b * M * (q.1 * (1 - p q.2.2) + q.2.1 * (1 - s)) -
      b * (q.1 * p q.2.2 + q.2.1 * s)
  let r := growth A / 2
  have hpc : Continuous p := hp.continuous
  have hg : Continuous growth := by dsimp [growth]; fun_prop
  have hgpos : 0 < growth A := by simpa [growth, A] using hpos
  have hr : 0 < r := div_pos hgpos (by norm_num)
  have hrg : r < growth A := by dsimp [r]; linarith
  obtain ⟨ρ, hρ, hgrowth⟩ :=
    Metric.eventually_nhds_iff.mp ((hg.continuousAt (x := A)).eventually (lt_mem_nhds hrg))
  obtain ⟨δ, hδ, hstay⟩ := hstable ρ hρ
  let zinit := δ / 2
  have hzinit : 0 < zinit := by dsimp [zinit]; linarith
  let vinit : Fin 3 → ℝ := ![zinit, 0, 1 / a]
  have hCf : ContDiff ℝ 1 f := coordinateField_contDiff a b d e l M s p hp
  have hAv : coordinates vstar = A := rfl
  have hbf : ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∀ i, v i = 0 → 0 ≤ f v i := by
    intro v hv i hi
    have hb := hbd (coordinates v) ⟨hv 1, hv 2, hv 0⟩
    fin_cases i
    · exact hb.2.2 hi
    · exact hb.1 hi
    · exact hb.2.1 hi
  obtain ⟨I, x, hx0, hIopen, hI0, hIord, hxd, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      Set.univ (fun q : ℝ × (Fin 3 → ℝ) => f q.2) 0 vinit isOpen_univ trivial
      (hCf.continuous.comp continuous_snd).continuousOn (by
        intro q _
        obtain ⟨L, S, hS, hL⟩ := hCf.locallyLipschitz q.2
        exact ⟨L, Set.univ ×ˢ S, prod_mem_nhds univ_mem hS,
          fun _ y z hy hz => hL.dist_le_mul y hy.1.2 z hz.1.2⟩)
  have hxnon (t : ℝ) (ht : t ∈ I) (htp : 0 ≤ t) : ∀ i, 0 ≤ x t i := by
    have hn := MetaMathlibExt.orthant_invariant_of_boundary_nonneg hCf.locallyLipschitz hbf
      (convex_Icc 0 t) (fun u hu => (hxd u (hIord 0 hI0 t ht hu)).2)
      ⟨le_rfl, htp⟩ (by
        rw [hx0]
        intro i; fin_cases i
        · exact hzinit.le
        · exact le_rfl
        · exact (one_div_pos.mpr ha).le)
    exact hn t ⟨htp, le_rfl⟩ htp
  have hxsol (t : ℝ) (ht : t ∈ I) (htp : 0 ≤ t) :
      IsSolutionOn F (fun u => coordinates (x u)) (Set.Icc 0 t) := by
    constructor
    · intro u hu
      change HasDerivWithinAt (coordinates ∘ x) (F (coordinates (x u))) (Set.Icc 0 t) u
      have hh := coordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
        (hxd u (hIord 0 hI0 t ht hu)).2
      exact (hh.congr_deriv (by simp [F, f, coordinateField])).hasDerivWithinAt
    · intro u hu
      have hn := hxnon u (hIord 0 hI0 t ht hu) hu.1
      exact ⟨hn 1, hn 2, hn 0⟩
  have hnear : dist (coordinates (x 0)) A < δ := by
    rw [hx0]
    have hd : dist (coordinates vinit) A = zinit := by
      simp [coordinates_apply, vinit, A, abs_of_nonneg hzinit.le]
    rw [hd]
    dsimp [zinit]
    linarith
  have hxstay (t : ℝ) (ht : t ∈ I) (htp : 0 ≤ t) : dist (coordinates (x t)) A < ρ :=
    hstay t htp (fun u => coordinates (x u)) (hxsol t ht htp) hnear t ⟨htp, le_rfl⟩
  have hxglobal : Set.Ici 0 ⊆ I := by
    intro B hB
    by_contra hBI
    obtain ⟨⟨c, hc, hcexit⟩, _⟩ := hexit (Set.Icc 0 B ×ˢ Metric.closedBall vstar ρ)
      (isCompact_Icc.prod (isCompact_closedBall _ _)) (by intro _ _; trivial)
    have hm : max c 0 ∈ I := by
      by_cases hc0 : c ≤ 0
      · simpa [max_eq_right hc0] using hI0
      · simpa [max_eq_left (le_of_not_ge hc0)] using hc
    have hmB : max c 0 ≤ B := by
      by_contra h
      exact hBI (hIord 0 hI0 (max c 0) hm ⟨hB, le_of_lt (lt_of_not_ge h)⟩)
    apply hcexit (max c 0) hm (le_max_left _ _)
    refine ⟨⟨le_max_right _ _, hmB⟩, ?_⟩
    rw [Metric.mem_closedBall, ← coordinates_dist, hAv]
    exact (hxstay (max c 0) hm (le_max_right _ _)).le
  have hgain (t : ℝ) (ht : 0 ≤ t) : r < growth (coordinates (x t)) :=
    hgrowth (hxstay t (hxglobal ht) ht)
  let v := fun t => Real.exp (-(r * t)) * x t 0
  have hvd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt v (Real.exp (-(r * t)) * x t 0 * (growth (coordinates (x t)) - r)) t := by
    have hd := hasDerivAt_pi.mp (hxd t (hxglobal ht)).2 0
    change HasDerivAt (fun t => x t 0) (x t 0 * growth (coordinates (x t))) t at hd
    have he : HasDerivAt (fun t => Real.exp (-(r * t))) (Real.exp (-(r * t)) * (-r)) t := by
      simpa only [id, neg_mul, mul_one] using ((hasDerivAt_id t).const_mul (-r)).exp
    exact (he.mul hd).congr_deriv (by ring)
  have hvn (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ Real.exp (-(r * t)) * x t 0 * (growth (coordinates (x t)) - r) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (hxnon t (hxglobal ht) ht 0))
      (sub_pos.mpr (hgain t ht)).le
  have hmono : MonotoneOn v (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hvd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hvd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hvn t (interior_subset ht))
  have hlarge : Tendsto (fun t => zinit * Real.exp (r * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)).const_mul_atTop hzinit
  obtain ⟨T, hTlarge, hT⟩ :=
    ((hlarge.eventually (eventually_gt_atTop ρ)).and (eventually_ge_atTop 0)).exists
  have hm := hmono (Set.self_mem_Ici) hT hT
  simp only [v, mul_zero, neg_zero, Real.exp_zero, one_mul, hx0, vinit, Matrix.cons_val_zero] at hm
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)] at hm
  have hbound : x T 0 < ρ := by
    calc x T 0 ≤ ‖x T - vstar‖ := by
          have hn := norm_le_pi_norm (x T - vstar) 0
          simpa [vstar, abs_of_nonneg (hxnon T (hxglobal hT) hT 0)] using hn
      _ = dist (coordinates (x T)) A := by rw [← dist_eq_norm, ← coordinates_dist, hAv]
      _ < ρ := hxstay T (hxglobal hT) hT
  exact (not_lt_of_ge (hm.trans hbound.le)) hTlarge

/-- **Trivial and virus-free equilibria.** Let `a ≥ 0`. The origin is an equilibrium and is
Lyapunov unstable. For `a > 0`, the sensitive-host-only equilibrium `(0, 1 / a, 0)` exists. It is
asymptotically stable, for `l > 0`, below `M = (d * a + b * s) / (b * (1 - s))` and Lyapunov
unstable above that threshold. Both inequalities are strict; no classification is asserted at
equality.

The stability clauses make the biological rate assumptions explicit: nonnegative acquisition
and death rates, decay rate and burst size, positive encounter rate, and `0 ≤ s < 1`. Positive
`l` is required for the eigenvalue `-l < 0`; `b > 0` and `s < 1` make the displayed threshold
well-defined. The immunity is either constant with `s ≤ p ≤ 1`, or the virus-dependent immunity
`p(z) = (1 - s) * exp(-k * z) + s` with `k > 0`. Stability is relative to the closed nonnegative
orthant.

Source: F. S. Berezovskaya, Y. I. Wolf, E. V. Koonin and G. P. Karev,
"Pseudo-chaotic oscillations in CRISPR-virus coevolution predicted by bifurcation analysis",
Biology Direct 9:13 (2014), Model (1), immunity function (3), and Statement 1,
https://doi.org/10.1186/1745-6150-9-13. -/
public theorem equilibrium_classification (a b d e l M s : ℝ) (p : ℝ → ℝ)
    (ha : 0 ≤ a) :
    field a b d e l M s p 0 = 0 ∧
    ¬ IsLyapunovStable (field a b d e l M s p) 0 ∧
    ∀ (ha_pos : 0 < a),
      field a b d e l M s p (0, 1 / a, 0) = 0 ∧
      ∀ (hl : 0 ≤ l) (he : 0 ≤ e) (hd : 0 ≤ d) (hM : 0 ≤ M) (hb : 0 < b)
        (hs : 0 ≤ s) (hs_lt : s < 1)
        (hp : (∃ p₀ : ℝ, s ≤ p₀ ∧ p₀ ≤ 1 ∧ p = fun _ => p₀) ∨
          (∃ k : ℝ, 0 < k ∧ p = fun z => (1 - s) * Real.exp (-k * z) + s)),
        (∀ (hl_pos : 0 < l), M < (d * a + b * s) / (b * (1 - s)) →
          IsAsymptoticallyStable (field a b d e l M s p) (0, 1 / a, 0)) ∧
        ((d * a + b * s) / (b * (1 - s)) < M →
          ¬ IsLyapunovStable (field a b d e l M s p) (0, 1 / a, 0)) := by
  refine ⟨?_, origin_unstable a b d e l M s p ha, ?_⟩
  · simp [field]
  · intro ha_pos
    refine ⟨?_, ?_⟩
    · rw [field_sensitive]
      simp [ha_pos.ne']
    · intro hl he hd hM hb hs hs_lt hp
      have hpC1 := immunity_contDiff s p hp
      have hboundary := field_boundary_nonneg a b d e l M s p hl he hs
      constructor
      · intro hl_pos hthreshold
        have hrate := (invasion_exponent_sign a b d M s ha_pos hb hs_lt).1.mpr hthreshold
        exact below_stable a b d e l M s p ha_pos hl_pos hpC1 hboundary hrate
      · intro hthreshold
        have hrate := (invasion_exponent_sign a b d M s ha_pos hb hs_lt).2.mpr hthreshold
        exact above_unstable a b d e l M s p ha_pos hpC1 hboundary hrate

end WantedExt.Biology.CRISPRVirusInvasionWanted
