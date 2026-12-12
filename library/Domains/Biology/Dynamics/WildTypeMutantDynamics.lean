/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Wild-type and mutant dynamics under mutagenesis

This module defines the mutagenesis operator and its trajectory for wild-type and mutant virus
abundances under mutagenesis, and proves their closed-form dynamics: the coordinates satisfy
the coupled wild-type and mutant equations, their sum satisfies the closed total-virus
equation, and at every nonnegative time the total, wild-type and mutant populations are the
stated exponentials. It also proves the mutation rate threshold for suppressing replication:
the total virus grows exponentially when `b (1 - u)^m > a` and declines to `0` when
`b (1 - u)^m < a`; for `a, b > 0` and `u < 1` the decline condition is a logarithmic criterion
on `u`, and for `0 < a < b`, `m ≥ 1` and `u < 1` it holds exactly when `u` exceeds the error
threshold.

Source: G. Lobinska, Y. Pilpel, M. A. Nowak, "Evolutionary safety of lethal mutagenesis driven
by antiviral treatment", PLoS Biology 21 (2023), e3002214, equations (23A)–(23C), (24) and
(25A)–(25C), and Introduction, "Treatment begins at (or near) peak virus load", for the error
threshold, https://doi.org/10.1371/journal.pbio.3002214.
-/

@[expose] public section

namespace WantedExt.Biology.WildTypeMutantDynamicsWanted

/-- **Mutagenesis operator.** Constant replication and clearance dynamics without back mutation,
with fidelity `q = 1 - u`: the linear map
`(x, y) ↦ (x (b q^{m+n} - a), x b q^m (1 - q^n) + y (b q^m - a))`, with matrix
`[[b q^{m+n} - a, 0], [b q^m (1 - q^n), b q^m - a]]`. The coordinates are wild-type and mutant
abundances, respectively. -/
def mutagenesisOperator (a b u : ℝ) (m n : ℕ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let q := 1 - u
  ((b * q ^ (m + n) - a) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((b * q ^ m * (1 - q ^ n)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (b * q ^ m - a) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- **Mutagenesis trajectory.** The unique global solution `z : ℝ → ℝ × ℝ` of the initial-value
problem `z' = A z`, `z(0) = (1, 0)`, with `A` the mutagenesis operator: one wild type and no
mutants at time `0`. It is supplied by global existence and uniqueness for homogeneous linear
ODEs. -/
noncomputable def mutagenesisTrajectory (a b u : ℝ) (m n : ℕ) : ℝ → ℝ × ℝ :=
  Classical.choose
    (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap
      (fun _ => mutagenesisOperator a b u m n) 0 (1, 0) continuous_const).exists

/-- The wild-type coordinate of the mutagenesis operator applied to a state. -/
private lemma mutagenesisOperator_fst (a b u : ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    (mutagenesisOperator a b u m n p).1 = (b * (1 - u) ^ (m + n) - a) * p.1 := by
  simp [mutagenesisOperator]

/-- The mutant coordinate of the mutagenesis operator applied to a state. -/
private lemma mutagenesisOperator_snd (a b u : ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    (mutagenesisOperator a b u m n p).2 =
      (b * (1 - u) ^ m * (1 - (1 - u) ^ n)) * p.1 + (b * (1 - u) ^ m - a) * p.2 := by
  simp [mutagenesisOperator]

/-- The trajectory satisfies its defining initial-value problem. -/
private lemma mutagenesisTrajectory_spec (a b u : ℝ) (m n : ℕ) :
    mutagenesisTrajectory a b u m n 0 = (1, 0) ∧
      ∀ t, HasDerivAt (mutagenesisTrajectory a b u m n)
        (mutagenesisOperator a b u m n (mutagenesisTrajectory a b u m n t)) t :=
  Classical.choose_spec
    (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap
      (fun _ => mutagenesisOperator a b u m n) 0 (1, 0) continuous_const).exists

/-- The wild-type coordinate satisfies its scalar equation. -/
private lemma hasDerivAt_traj_fst (a b u : ℝ) (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).1)
      ((mutagenesisTrajectory a b u m n t).1 * (b * (1 - u) ^ (m + n) - a)) t := by
  have hspec := (mutagenesisTrajectory_spec a b u m n).2 t
  have hproj : HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).1)
      ((mutagenesisOperator a b u m n (mutagenesisTrajectory a b u m n t)).1) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hspec
  rw [mutagenesisOperator_fst] at hproj
  exact hproj.congr_deriv (by ring)

/-- The mutant coordinate satisfies its scalar equation. -/
private lemma hasDerivAt_traj_snd (a b u : ℝ) (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).2)
      ((mutagenesisTrajectory a b u m n t).1 * b * (1 - u) ^ m * (1 - (1 - u) ^ n) +
        (mutagenesisTrajectory a b u m n t).2 * (b * (1 - u) ^ m - a)) t := by
  have hspec := (mutagenesisTrajectory_spec a b u m n).2 t
  have hproj : HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).2)
      ((mutagenesisOperator a b u m n (mutagenesisTrajectory a b u m n t)).2) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hspec
  rw [mutagenesisOperator_snd] at hproj
  exact hproj.congr_deriv (by ring)

/-- The total virus satisfies the closed equation, since `q ^ (m + n) = q ^ m * q ^ n`. -/
private lemma hasDerivAt_traj_add (a b u : ℝ) (m n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun t => (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2)
      (((mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2) *
        (b * (1 - u) ^ m - a)) t := by
  have h := (hasDerivAt_traj_fst a b u m n t).add (hasDerivAt_traj_snd a b u m n t)
  refine h.congr_deriv ?_
  rw [pow_add]
  ring

/-- A scalar function with `f 0 = 1` and `f' = c f` everywhere is the exponential. -/
private lemma scalar_exp_of_linear (c : ℝ) (f : ℝ → ℝ) (h0 : f 0 = 1)
    (hf : ∀ t, HasDerivAt f (c * f t) t) (T : ℝ) : f T = Real.exp (c * T) := by
  obtain ⟨g, -, huniq⟩ :=
    ODE.existsUnique_hasDerivAt_eq_continuousLinearMap
      (fun _ : ℝ => c • ContinuousLinearMap.id ℝ ℝ) 0 1 continuous_const
  have hfg : f = g := by
    refine huniq f ⟨h0, fun t => ?_⟩
    simpa using hf t
  have hexp : ∀ t, HasDerivAt (fun t => Real.exp (c * t)) (c * Real.exp (c * t)) t := by
    intro t
    have hlin : HasDerivAt (fun y : ℝ => c * y) c t := hasDerivAt_const_mul c
    have he : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * c) t := hlin.exp
    exact he.congr_deriv (by ring)
  have heg : (fun t => Real.exp (c * t)) = g := by
    refine huniq _ ⟨by simp, fun t => ?_⟩
    simpa using hexp t
  have heq : f = fun t => Real.exp (c * t) := hfg.trans heg.symm
  simpa using congrFun heq T

/-- Initial values, equations and closed forms for the trajectory coordinates. -/
private theorem dynamics_core (a b u : ℝ) (m n : ℕ) :
    (mutagenesisTrajectory a b u m n 0).1 = 1 ∧
      (mutagenesisTrajectory a b u m n 0).2 = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).1)
          ((mutagenesisTrajectory a b u m n t).1 * (b * (1 - u) ^ (m + n) - a)) t ∧
        HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).2)
          ((mutagenesisTrajectory a b u m n t).1 * b * (1 - u) ^ m * (1 - (1 - u) ^ n) +
            (mutagenesisTrajectory a b u m n t).2 * (b * (1 - u) ^ m - a)) t ∧
        HasDerivAt
          (fun t =>
            (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2)
          (((mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2) *
            (b * (1 - u) ^ m - a)) t) ∧
      ∀ T : ℝ, 0 ≤ T →
        (mutagenesisTrajectory a b u m n T).1 + (mutagenesisTrajectory a b u m n T).2 =
            Real.exp ((b * (1 - u) ^ m - a) * T) ∧
        (mutagenesisTrajectory a b u m n T).1 =
          Real.exp ((b * (1 - u) ^ (m + n) - a) * T) ∧
        (mutagenesisTrajectory a b u m n T).2 =
          Real.exp ((b * (1 - u) ^ m - a) * T) - Real.exp ((b * (1 - u) ^ (m + n) - a) * T) := by
  have hz0 := (mutagenesisTrajectory_spec a b u m n).1
  have hx0 : (mutagenesisTrajectory a b u m n 0).1 = 1 := by rw [hz0]
  have hy0 : (mutagenesisTrajectory a b u m n 0).2 = 0 := by rw [hz0]
  have hder : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).1)
        ((mutagenesisTrajectory a b u m n t).1 * (b * (1 - u) ^ (m + n) - a)) t ∧
      HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).2)
        ((mutagenesisTrajectory a b u m n t).1 * b * (1 - u) ^ m * (1 - (1 - u) ^ n) +
          (mutagenesisTrajectory a b u m n t).2 * (b * (1 - u) ^ m - a)) t ∧
      HasDerivAt
        (fun t =>
          (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2)
        (((mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2) *
          (b * (1 - u) ^ m - a)) t :=
    fun t _ =>
      ⟨hasDerivAt_traj_fst a b u m n t, hasDerivAt_traj_snd a b u m n t,
        hasDerivAt_traj_add a b u m n t⟩
  have hxT : ∀ T : ℝ, 0 ≤ T →
      (mutagenesisTrajectory a b u m n T).1 =
        Real.exp ((b * (1 - u) ^ (m + n) - a) * T) := by
    intro T _
    refine scalar_exp_of_linear (b * (1 - u) ^ (m + n) - a)
      (fun t => (mutagenesisTrajectory a b u m n t).1) hx0 ?_ T
    intro t
    exact (hasDerivAt_traj_fst a b u m n t).congr_deriv (by ring)
  have hv0 : (mutagenesisTrajectory a b u m n 0).1 + (mutagenesisTrajectory a b u m n 0).2 = 1 := by
    rw [hx0, hy0, add_zero]
  have hvT : ∀ T : ℝ, 0 ≤ T →
      (mutagenesisTrajectory a b u m n T).1 + (mutagenesisTrajectory a b u m n T).2 =
        Real.exp ((b * (1 - u) ^ m - a) * T) := by
    intro T _
    refine scalar_exp_of_linear (b * (1 - u) ^ m - a)
      (fun t => (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2)
      hv0 ?_ T
    intro t
    exact (hasDerivAt_traj_add a b u m n t).congr_deriv (by ring)
  have hyT : ∀ T : ℝ, 0 ≤ T →
      (mutagenesisTrajectory a b u m n T).2 =
        Real.exp ((b * (1 - u) ^ m - a) * T) - Real.exp ((b * (1 - u) ^ (m + n) - a) * T) := by
    intro T hT
    have h1 := hvT T hT
    have h2 := hxT T hT
    linarith
  exact ⟨hx0, hy0, hder, fun T hT => ⟨hvT T hT, hxT T hT, hyT T hT⟩⟩

/-- With constant replication rate `b`, clearance rate `a`, and per-base fidelity `q = 1 - u`,
ignoring back mutation, let `m` count positions whose mutation is lethal and `n` count further
positions whose mutation produces the mutant of interest. Starting from `x(0) = 1`, `y(0) = 0`,
the wild-type and mutant populations satisfy the coupled equations below, and their sum
`v = x + y` satisfies the closed total-virus equation. At every nonnegative time `T`, the total
and wild-type populations are the stated exponentials, and the mutant population is their
difference. The algebraic statement allows arbitrary real `a`, `b`, and `u`; in particular it
includes the biological range `a ≥ 0`, `b ≥ 0`, and `0 ≤ u ≤ 1`.

Source: G. Lobinska, Y. Pilpel, M. A. Nowak, "Evolutionary safety of lethal mutagenesis driven
by antiviral treatment", PLoS Biology 21 (2023), e3002214, equations (23A)–(23C) and
(25A)–(25C), https://doi.org/10.1371/journal.pbio.3002214. -/
public theorem wildType_mutant_dynamics (a b u : ℝ) (m n : ℕ) :
    let q := 1 - u
    let x := fun t => (mutagenesisTrajectory a b u m n t).1
    let y := fun t => (mutagenesisTrajectory a b u m n t).2
    let v := fun t => x t + y t
    x 0 = 1 ∧ y 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt x (x t * (b * q ^ (m + n) - a)) t ∧
        HasDerivAt y (x t * b * q ^ m * (1 - q ^ n) + y t * (b * q ^ m - a)) t ∧
        HasDerivAt v (v t * (b * q ^ m - a)) t) ∧
      (∀ T : ℝ, 0 ≤ T →
        v T = Real.exp ((b * q ^ m - a) * T) ∧
        x T = Real.exp ((b * q ^ (m + n) - a) * T) ∧
        y T = Real.exp ((b * q ^ m - a) * T) - Real.exp ((b * q ^ (m + n) - a) * T))
    := dynamics_core a b u m n

/- The total virus is the exponential `t ↦ e^{(b (1 - u)^m - a) t}` at every nonnegative time. -/
private lemma total_eq_exp (a b u : ℝ) (m n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (mutagenesisTrajectory a b u m n T).1 + (mutagenesisTrajectory a b u m n T).2 =
      Real.exp ((b * (1 - u) ^ m - a) * T) :=
  ((wildType_mutant_dynamics a b u m n).2.2.2 T hT).1

open Filter Topology in
/- The total virus is the exponential with rate `b (1 - u)^m - a` on `[0, ∞)`, strictly monotone
there in the direction of that rate, and tends to `∞` or to `0` accordingly. -/
private lemma total_growth (a b u : ℝ) (m n : ℕ) :
    let v := fun t => (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2
    (∀ t, 0 ≤ t → v t = Real.exp ((b * (1 - u) ^ m - a) * t)) ∧
      (a < b * (1 - u) ^ m → StrictMonoOn v (Set.Ici 0) ∧ Tendsto v atTop atTop) ∧
      (b * (1 - u) ^ m < a → StrictAntiOn v (Set.Ici 0) ∧ Tendsto v atTop (𝓝 0)) := by
  intro v
  set c := b * (1 - u) ^ m - a with hc
  have hv : ∀ T : ℝ, 0 ≤ T → v T = Real.exp (c * T) := fun T hT => total_eq_exp a b u m n hT
  have hev : (fun t => Real.exp (c * t)) =ᶠ[atTop] v :=
    (eventually_ge_atTop 0).mono fun T hT => (hv T hT).symm
  refine ⟨hv, fun h => ⟨fun s hs t ht hst => ?_, ?_⟩, fun h => ⟨fun s hs t ht hst => ?_, ?_⟩⟩
  · have hc0 : 0 < c := by rw [hc]; linarith
    rw [hv s hs, hv t ht]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst hc0)
  · have hc0 : 0 < c := by rw [hc]; linarith
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc0)).congr' hev
  · have hc0 : c < 0 := by rw [hc]; linarith
    rw [hv s hs, hv t ht]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst hc0)
  · have hc0 : c < 0 := by rw [hc]; linarith
    exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc0)).congr' hev

/- With `a, b > 0` and `u < 1`, the decline condition `b (1 - u)^m < a` is the logarithmic
condition `log (b / a) < m log (1 / (1 - u))`. -/
private lemma decline_iff_log {a b u : ℝ} (m : ℕ) (ha : 0 < a) (hb : 0 < b) (hu1 : u < 1) :
    b * (1 - u) ^ m < a ↔ Real.log (b / a) < m * Real.log (1 / (1 - u)) := by
  have hq : 0 < 1 - u := by linarith
  have hqm : 0 < (1 - u) ^ m := pow_pos hq m
  rw [← Real.log_lt_log_iff (mul_pos hb hqm) ha, Real.log_mul hb.ne' hqm.ne', Real.log_pow,
    Real.log_div hb.ne' ha.ne', one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

/- `u ≤ log (1 / (1 - u)) ≤ u / (1 - u)` for `u < 1`. -/
private lemma log_inv_one_sub_bounds {u : ℝ} (hu1 : u < 1) :
    u ≤ Real.log (1 / (1 - u)) ∧ Real.log (1 / (1 - u)) ≤ u / (1 - u) := by
  have hq : 0 < 1 - u := by linarith
  constructor
  · rw [one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hq]
  · have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hq)
    have he : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp; ring
    linarith

/- For `0 < a < b` and `m ≥ 1`, the error threshold `u_e = 1 - (a / b)^{1/m}` lies in `(0, 1)`,
solves `b (1 - u_e)^m = a`, is the only solution below `1`, and separates growth from decline
there. -/
private lemma error_threshold {a b : ℝ} {m : ℕ} (ha : 0 < a) (hab : a < b) (hm : 1 ≤ m) :
    let ue := 1 - (a / b) ^ ((m : ℝ)⁻¹)
    0 < ue ∧ ue < 1 ∧ b * (1 - ue) ^ m = a ∧
      (∀ u, u < 1 → b * (1 - u) ^ m = a → u = ue) ∧
      ∀ u, u < 1 → (b * (1 - u) ^ m < a ↔ ue < u) := by
  intro ue
  have hb : 0 < b := ha.trans hab
  have hm0 : m ≠ 0 := by omega
  set r := a / b with hr
  have hr0 : 0 < r := div_pos ha hb
  have hr1 : r < 1 := (div_lt_one hb).mpr hab
  set s := r ^ ((m : ℝ)⁻¹) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hsm : s ^ m = r := Real.rpow_inv_natCast_pow hr0.le hm0
  have hs1 : s < 1 := by
    rw [hs]
    exact Real.rpow_lt_one hr0.le hr1 (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hm0))
  have key : ∀ u : ℝ, u < 1 → (b * (1 - u) ^ m = a ↔ (1 - u) ^ m = s ^ m) ∧
      (b * (1 - u) ^ m < a ↔ (1 - u) ^ m < s ^ m) := by
    intro u _
    rw [hsm, hr]
    constructor
    · rw [eq_div_iff hb.ne', mul_comm]
    · rw [lt_div_iff₀ hb, mul_comm]
  have hue : ue = 1 - s := rfl
  rw [hue]
  refine ⟨by linarith, by linarith, ?_, fun u hu1 h => ?_, fun u hu1 => ?_⟩
  · rw [sub_sub_cancel, hsm, hr]
    field_simp
  · have hq : 0 ≤ 1 - u := by linarith
    have := (pow_left_inj₀ hq hs0.le hm0).mp (((key u hu1).1).mp h)
    linarith
  · have hq : 0 ≤ 1 - u := by linarith
    rw [(key u hu1).2, pow_lt_pow_iff_left₀ hq hs0.le hm0]
    constructor <;> intro h <;> linarith

open Filter Topology in
/-- **Mutation rate threshold for suppressing replication.** In the within-host model of
`mutagenesisTrajectory`, with replication rate `b`, clearance rate `a`, mutation rate `u` per
position (fidelity `q = 1 - u`), `m` positions whose mutation is lethal and `n` further
positions, started from one wild-type virus and no mutants, let `x(t)` and `y(t)` be the
wild-type and mutant abundances and `v(t) = x(t) + y(t)` the total virus.

1. For `t ≥ 0`, `v(t) = e^{(b (1 - u)^m - a) t}`, so the total virus grows exponentially when
   `b (1 - u)^m > a`. If `b (1 - u)^m > a`, then `v` is strictly increasing on `[0, ∞)` and
   `v(t) → ∞`; if `b (1 - u)^m < a`, then `v` is strictly decreasing on `[0, ∞)` and `v(t) → 0`.
   This holds for all real `a`, `b`, `u`.
2. Let `a > 0`, `b > 0` and let `u₁ < 1` be a mutation rate, such as one a mutagenic treatment
   induces. The decline condition `b (1 - u₁)^m < a` holds exactly when
   `log (b / a) < m log (1 / (1 - u₁))`. The condition `log (b / a) < m u₁` is sufficient for it,
   and `log (b / a) < m u₁ / (1 - u₁)` is necessary.
3. Let `0 < a < b` and `m ≥ 1`. The error threshold `u_e = 1 - (a / b)^{1/m}` lies in `(0, 1)`
   and is the unique `u < 1` with `b (1 - u)^m = a`; for `u < 1`, `b (1 - u)^m < a` exactly when
   `u > u_e`.

Source: G. Lobinska, Y. Pilpel, M. A. Nowak, "Evolutionary safety of lethal mutagenesis driven
by antiviral treatment", PLoS Biology 21 (2023), e3002214, Methods, "Evolutionary safety in a
simplified setting", equations (23C), (24) and (25A), and Introduction, "Treatment begins at
(or near) peak virus load", which defines the error threshold `u_e` by `b (1 - u_e)^m = a₀`,
with `a₀` the clearance rate of the growth phase, and states that above it the population
cannot grow, https://doi.org/10.1371/journal.pbio.3002214. The source states (24) as the condition
`u₁ > log (b / a) / m`; the exact equivalence and the two bounds in 2, and in 3 the formula for
`u_e`, its range, its uniqueness and the converse that `b (1 - u)^m < a` forces `u > u_e`, are
derived here. -/
public theorem mutation_rate_threshold :
    (∀ (a b u : ℝ) (m n : ℕ),
      let v := fun t =>
        (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2
      (∀ t, 0 ≤ t → v t = Real.exp ((b * (1 - u) ^ m - a) * t)) ∧
        (a < b * (1 - u) ^ m → StrictMonoOn v (Set.Ici 0) ∧ Tendsto v atTop atTop) ∧
        (b * (1 - u) ^ m < a → StrictAntiOn v (Set.Ici 0) ∧ Tendsto v atTop (𝓝 0))) ∧
    (∀ (a b u₁ : ℝ) (m : ℕ), 0 < a → 0 < b → u₁ < 1 →
      (b * (1 - u₁) ^ m < a ↔ Real.log (b / a) < m * Real.log (1 / (1 - u₁))) ∧
        (Real.log (b / a) < m * u₁ → b * (1 - u₁) ^ m < a) ∧
        (b * (1 - u₁) ^ m < a → Real.log (b / a) < m * (u₁ / (1 - u₁)))) ∧
    (∀ (a b : ℝ) (m : ℕ), 0 < a → a < b → 1 ≤ m →
      let ue := 1 - (a / b) ^ ((m : ℝ)⁻¹)
      0 < ue ∧ ue < 1 ∧ b * (1 - ue) ^ m = a ∧
        (∀ u, u < 1 → b * (1 - u) ^ m = a → u = ue) ∧
        ∀ u, u < 1 → (b * (1 - u) ^ m < a ↔ ue < u)) := by
  refine ⟨fun a b u m n => total_growth a b u m n, fun a b u₁ m ha hb hu1 => ?_,
    fun a b m ha hab hm => error_threshold ha hab hm⟩
  obtain ⟨hlo, hhi⟩ := log_inv_one_sub_bounds hu1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨decline_iff_log m ha hb hu1, fun h => ?_, fun h => ?_⟩
  · exact (decline_iff_log m ha hb hu1).mpr (h.trans_le (mul_le_mul_of_nonneg_left hlo hm0))
  · exact ((decline_iff_log m ha hb hu1).mp h).trans_le (mul_le_mul_of_nonneg_left hhi hm0)

end WantedExt.Biology.WildTypeMutantDynamicsWanted
