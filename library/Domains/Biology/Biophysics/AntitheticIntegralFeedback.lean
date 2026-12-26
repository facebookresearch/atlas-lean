/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Tactic.Linarith

/-! # Set-point tracking by antithetic integral feedback

Only the reference and measurement reactions change the difference of the controller
populations. We integrate their rates by conditioning on each jump-chain prefix, then use
non-explosion to telescope the changes. Uniform second moments turn convergence of the
state probabilities into convergence of the relevant means.
-/

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

@[expose] public section

section JumpHold

variable {σ : Type*} [DecidableEq σ]

/-- The total jump rate `q(x) = ∑_{y ≠ x} q(x, y)`. -/
noncomputable def totalRate (q : σ → σ → ℝ) (x : σ) : ℝ :=
  ∑' y, if y = x then 0 else q x y

/-- The holding rate: the total rate, or `1` when the total rate is `0`. When the off-diagonal row
`y ↦ q x y` is nonnegative and summable, a zero total means that `x` is absorbing, and the `1` is
a fictitious self-loop. In general a zero total need not mean that: a row that is not summable has
total `0`, and real entries such as `1` and `-1` cancel. -/
noncomputable def holdRate (q : σ → σ → ℝ) (x : σ) : ℝ :=
  if totalRate q x = 0 then 1 else totalRate q x

/-- The jump quotients of the rates: `q(x, y)/q(x)` for `y ≠ x`, and staying put (`1` at `y = x`,
`0` elsewhere) when the total rate `q(x)` is `0`. When the off-diagonal row `y ↦ q x y` is
nonnegative and summable, they are the transition probabilities of the jump chain. In general they
are raw quotients: for a row with off-diagonal entries `2` and `-1` the total is `1` and one
quotient is `-1`. -/
noncomputable def jumpProb (q : σ → σ → ℝ) (x y : σ) : ℝ :=
  if totalRate q x = 0 then (if y = x then 1 else 0)
  else (if y = x then 0 else q x y / totalRate q x)

/-- `(Y, E)` under `P` is a jump–hold realization of the chain with rates `q`: `P` is a
probability measure; each `Y n` is measurable; the probability that `Y` starts with a given path
is that of its first state times the factors `ENNReal.ofReal (jumpProb q y y')` of its steps, so
that `Y` is a Markov chain with transition probabilities `jumpProb q` (and arbitrary initial law)
when every off-diagonal row of `q` is nonnegative and summable; the clocks `E n` are independent
and exponential of rate `1`; and the clocks are independent of `Y`. -/
def IsJumpHold [MeasurableSpace σ] (q : σ → σ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ n, Measurable (Y n)) ∧
    (∀ (n : ℕ) (ys : Fin (n + 2) → σ),
      P {ω | ∀ i : Fin (n + 2), Y i ω = ys i} =
        P {ω | Y 0 ω = ys 0} *
          ∏ i : Fin (n + 1), ENNReal.ofReal (jumpProb q (ys i.castSucc) (ys i.succ))) ∧
    (∀ n, HasLaw (E n) (expMeasure 1) P) ∧ iIndepFun E P ∧
    IndepFun (fun ω n => E n ω) (fun ω n => Y n ω) P

/-- The `n`-th jump time `T_n = ∑_{k < n} E_k / holdRate (Y_k)`. -/
noncomputable def jumpTime (q : σ → σ → ℝ) {Ω : Type*} (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ)
    (ω : Ω) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, E k ω / holdRate q (Y k ω)

open Classical in
/-- The state at time `t`: `Y n` for the first `n` with `T_n ≤ t < T_{n+1}` (and `Y 0` if there
is none, which happens for `t < 0` and, for `t ≥ 0`, only after an explosion). -/
noncomputable def stateAt (q : σ → σ → ℝ) {Ω : Type*} (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ)
    (ω : Ω) (t : ℝ) : σ :=
  if h : ∃ n, jumpTime q Y E ω n ≤ t ∧ t < jumpTime q Y E ω (n + 1) then Y (Nat.find h) ω
  else Y 0 ω

/-- `π` is a stationary law: it is a probability distribution, and every jump–hold realization
with initial law `π` is non-explosive and has law `π` at every time `t ≥ 0`. -/
def IsStationaryLaw [MeasurableSpace σ] (q : σ → σ → ℝ) (π : σ → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ HasSum π 1 ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ),
      IsJumpHold q P Y E → (∀ y, (P {ω | Y 0 ω = y}).toReal = π y) →
        (∀ᵐ ω ∂P, Tendsto (jumpTime q Y E ω) atTop atTop) ∧
          ∀ t, 0 ≤ t → ∀ y, (P {ω | stateAt q Y E ω t = y}).toReal = π y

/-- The chain with rates `q` is ergodic on the state space `Λ`: there is a stationary law `π`
such that every jump–hold realization started at a state `x₀ ∈ Λ` is non-explosive and its law at
time `t` converges pointwise to `π` as `t → ∞`. -/
def IsErgodic [MeasurableSpace σ] (q : σ → σ → ℝ) (Λ : Set σ) : Prop :=
  ∃ π : σ → ℝ, IsStationaryLaw q π ∧
    ∀ x₀ ∈ Λ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → σ)
      (E : ℕ → Ω → ℝ), IsJumpHold q P Y E → (∀ᵐ ω ∂P, Y 0 ω = x₀) →
        (∀ᵐ ω ∂P, Tendsto (jumpTime q Y E ω) atTop atTop) ∧
          ∀ y, Tendsto (fun t => (P {ω | stateAt q Y E ω t = y}).toReal) atTop (𝓝 (π y))

end JumpHold

variable {d K : ℕ}

/-- An open-loop stochastic reaction network on the `d + 1` species `X_1, …, X_{d+1}` (indexed
by `Fin (d + 1)`), with stoichiometry vectors `ζ j` and propensities `prop j`: nonnegative, and
positive only at states where the jump stays in `ℕ^{d+1}`. -/
structure OpenLoop (d K : ℕ) where
  /-- The stoichiometry vector of reaction `j`. -/
  ζ : Fin K → Fin (d + 1) → ℤ
  /-- The propensity of reaction `j`. -/
  prop : Fin K → (Fin (d + 1) → ℕ) → ℝ
  prop_nonneg : ∀ j x, 0 ≤ prop j x
  admissible : ∀ j x, 0 < prop j x → ∀ i, 0 ≤ (x i : ℤ) + ζ j i

/-- The state `x + v`, truncated at `0` in each coordinate. -/
def shift (x : Fin (d + 1) → ℕ) (v : Fin (d + 1) → ℤ) : Fin (d + 1) → ℕ :=
  fun i => ((x i : ℤ) + v i).toNat

/-- The jump rates of the closed loop on states `(x, z₁, z₂)`: the open-loop reactions, the
reference `∅ → Z_1` (rate `μ`), the measurement `∅ → Z_2` (rate `θ x_ℓ`), the comparison
`Z_1 + Z_2 → ∅` (rate `η z₁ z₂`) and the actuation `∅ → X_1` (rate `k z₁`). -/
noncomputable def closedLoopRate (net : OpenLoop d K) (μ θ η k : ℝ) (ℓ : Fin (d + 1))
    (p p' : (Fin (d + 1) → ℕ) × ℕ × ℕ) : ℝ :=
  (∑ j, if p' = (shift p.1 (net.ζ j), p.2) then net.prop j p.1 else 0) +
    (if p' = (p.1, p.2.1 + 1, p.2.2) then μ else 0) +
    (if p' = (p.1, p.2.1, p.2.2 + 1) then θ * p.1 ℓ else 0) +
    (if p' = (p.1, p.2.1 - 1, p.2.2 - 1) then η * p.2.1 * p.2.2 else 0) +
    (if p' = (Function.update p.1 0 (p.1 0 + 1), p.2) then k * p.2.1 else 0)

/-- The realization has uniformly bounded first- and second-order moments: there is `M < ∞` with
`E[X_i(t)²] ≤ M`, `E[Z_1(t)²] ≤ M` and `E[Z_2(t)²] ≤ M` for all `t ≥ 0` and all `i` (which bounds
the first and mixed second moments). -/
def HasBoundedMoments (q : ((Fin (d + 1) → ℕ) × ℕ × ℕ) → ((Fin (d + 1) → ℕ) × ℕ × ℕ) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → (Fin (d + 1) → ℕ) × ℕ × ℕ)
    (E : ℕ → Ω → ℝ) : Prop :=
  ∃ M : ENNReal, M < ⊤ ∧ ∀ t, 0 ≤ t →
    (∀ i, ∫⁻ ω, ((stateAt q Y E ω t).1 i : ENNReal) ^ 2 ∂P ≤ M) ∧
    ∫⁻ ω, ((stateAt q Y E ω t).2.1 : ENNReal) ^ 2 ∂P ≤ M ∧
    ∫⁻ ω, ((stateAt q Y E ω t).2.2 : ENNReal) ^ 2 ∂P ≤ M

end

noncomputable section

variable {d K : ℕ}

section Clocks

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

-- At a fixed arrival time, integrate the survival probability of the next holding time.
private lemma clockIntegral {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (t : ℝ) :
    expMeasure 1 {e | a + e / r ≤ t} = ENNReal.ofReal r *
      ∫⁻ s in Icc 0 t, expMeasure 1 {e | a ≤ s ∧ s < a + e / r} := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hset : {e : ℝ | a + e / r ≤ t} = Iic ((t - a) * r) := by
    ext e
    simp only [mem_ofPred_eq, mem_Iic, ← div_le_iff₀ hr, le_sub_iff_add_le']
  rw [hset, ← ofReal_measureReal, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one,
    one_mul, mul_comm (t - a)]
  simp only [mul_nonneg_iff_of_pos_left hr]
  rw [← lintegral_exponentialPDF_eq_antiDeriv hr (t - a)]
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_sub_right_eq_self _ a,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun s => ?_
  by_cases h : a ≤ s
  · have hs : {e : ℝ | a ≤ s ∧ s < a + e / r} = Ioi ((s - a) * r) := by
      ext e
      simp only [mem_ofPred_eq, h, true_and, mem_Ioi, ← lt_div_iff₀ hr, sub_lt_iff_lt_add']
    simp only [indicator, mem_Iic, sub_le_sub_iff_right, mem_Icc, ha.trans h, true_and, hs,
      exponentialPDF_of_nonneg (sub_nonneg.mpr h)]
    rw [← ofReal_measureReal, expMeasure_real_Ioi_of_nonneg zero_lt_one
      (mul_nonneg (sub_nonneg.mpr h) hr.le), one_mul, mul_comm (s - a), ENNReal.ofReal_mul hr.le]
  · simp [indicator, exponentialPDF_of_neg (sub_neg.mpr (not_le.mp h)), h]

private def window (r s : ℝ) := {p : ℝ × ℝ | p.1 ≤ s ∧ s < p.1 + p.2 / r}

private lemma measurable_window (r s : ℝ) : MeasurableSet (window r s) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.add (measurable_snd.div_const r)))

private lemma clockBalance [IsProbabilityMeasure P] {T D : Ω → ℝ}
    (hT : AEMeasurable T P) (hn : ∀ᵐ ω ∂P, 0 ≤ T ω) (hD : HasLaw D (expMeasure 1) P)
    (hi : IndepFun T D P) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    P {ω | T ω + D ω / r ≤ t} = ENNReal.ofReal r *
      ∫⁻ s in Icc 0 t, P {ω | T ω ≤ s ∧ s < T ω + D ω / r} := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hp (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
      P {ω | (T ω, D ω) ∈ A} = ∫⁻ a, expMeasure 1 (Prod.mk a ⁻¹' A) ∂P.map T := by
    change P ((fun ω => (T ω, D ω)) ⁻¹' A) = _
    rw [← Measure.map_apply_of_aemeasurable (hT.prodMk hD.aemeasurable) hA,
      hi.map_prod_eq_prod_map_map hT hD.aemeasurable, hD.map_eq, Measure.prod_apply hA]
  have hw (s : ℝ) := hp (window r s) (measurable_window r s)
  change P {ω | (T ω, D ω) ∈ {p : ℝ × ℝ | p.1 + p.2 / r ≤ t}} = ENNReal.ofReal r *
    ∫⁻ s in Icc 0 t, P {ω | (T ω, D ω) ∈ window r s}
  rw [hp _ (measurableSet_le (by fun_prop) measurable_const)]
  simp_rw [hw]
  rw [lintegral_lintegral_swap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · have hpos : ∀ᵐ a ∂P.map T, 0 ≤ a := (ae_map_iff hT measurableSet_Ici).2 hn
    apply lintegral_congr_ae
    filter_upwards [hpos] with a ha using clockIntegral ha hr t
  · exact (measurable_measure_prodMk_left
      (s := {x : (ℝ × ℝ) × ℝ | (x.1.2, x.2) ∈ window r x.1.1})
      ((measurableSet_le (measurable_snd.comp measurable_fst)
        (measurable_fst.comp measurable_fst)).inter
        (measurableSet_lt (measurable_fst.comp measurable_fst)
          ((measurable_snd.comp measurable_fst).add (measurable_snd.div_const r))))).aemeasurable

end Clocks

section Paths

variable {σ Ω : Type} [MeasurableSpace σ]
  [DecidableEq σ] [MeasurableSpace Ω] {q : σ → σ → ℝ} {P : Measure Ω}
  {Y : ℕ → Ω → σ} {E : ℕ → Ω → ℝ}

private def prefixAt (Y : ℕ → Ω → σ) (n : ℕ) (ω : Ω) (i : Fin (n + 1)) := Y i ω

private lemma prefixLaw (h : IsJumpHold q P Y E) (n : ℕ) (y : Fin (n + 1) → σ) :
    P {ω | prefixAt Y n ω = y} = P {ω | Y 0 ω = y 0} *
      ∏ i : Fin n, ENNReal.ofReal (jumpProb q (y i.castSucc) (y i.succ)) := by
  cases n with
  | zero => simp [prefixAt, funext_iff, Fin.forall_fin_one]
  | succ n => simpa only [prefixAt, funext_iff] using h.2.2.1 n y

private lemma prefixStep (h : IsJumpHold q P Y E) (n : ℕ) (y : Fin (n + 1) → σ) (z : σ) :
    P {ω | prefixAt Y n ω = y ∧ Y (n + 1) ω = z} = P {ω | prefixAt Y n ω = y} *
      ENNReal.ofReal (jumpProb q (y (Fin.last n)) z) := by
  let w : Fin (n + 2) → σ := Fin.snoc y z
  have hw : {ω | prefixAt Y n ω = y ∧ Y (n + 1) ω = z} =
      {ω | prefixAt Y (n + 1) ω = w} := by
    ext ω
    simp only [mem_ofPred_eq, funext_iff, prefixAt, w]
    rw [Fin.forall_fin_succ' (n := n + 1)]
    simp
  rw [hw, prefixLaw h, prefixLaw h, Fin.prod_univ_castSucc, mul_assoc]
  have hzero : w 0 = y 0 := by simp [w]
  simp only [hzero, w, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

private lemma clocksPos (h : IsJumpHold q P Y E) : ∀ᵐ ω ∂P, ∀ n, 0 ≤ E n ω := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  refine ae_all_iff.mpr fun n => ?_
  suffices ∀ᵐ ω ∂P, 0 < E n ω from this.mono fun ω hω => hω.le
  rw [ae_iff]
  simp only [not_lt]
  rw [(h.2.2.2.1 n).measure_eq (p := fun x => x ≤ 0) measurableSet_Iic]
  change expMeasure 1 (Iic 0) = 0
  rw [← ofReal_measureReal, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
  simp

private def arrival (q : σ → σ → ℝ) {n : ℕ} (y : Fin (n + 1) → σ) (e : ℕ → ℝ) :=
  ∑ i : Fin n, e i / holdRate q (y i.castSucc)

omit [MeasurableSpace σ] [MeasurableSpace Ω] in
private lemma arrival_eq {n : ℕ} {y : Fin (n + 1) → σ} {ω : Ω} (hy : prefixAt Y n ω = y) :
    jumpTime q Y E ω n = arrival q y (fun i => E i ω) := by
  subst y
  rw [jumpTime, ← Fin.sum_univ_eq_sum_range]
  rfl

private lemma arrival_indep (h : IsJumpHold q P Y E) {n : ℕ} (y : Fin (n + 1) → σ) :
    IndepFun (fun ω => arrival q y (fun i => E i ω)) (E n) P := by
  have hi := h.2.2.2.2.1.indepFun_finset₀ (Finset.range n) {n} (by simp)
    (fun i => (h.2.2.2.1 i).aemeasurable)
  exact hi.comp (γ' := ℝ) (φ := fun e => ∑ i : Fin n,
      e ⟨i, Finset.mem_range.mpr i.isLt⟩ / holdRate q (y i.castSucc))
    (ψ := fun e => e ⟨n, Finset.mem_singleton_self n⟩) (by fun_prop)
    (measurable_pi_apply (X := fun _ : ↥({n} : Finset ℕ) => ℝ) ⟨n, by simp⟩)

private def active (q : σ → σ → ℝ) (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) :=
  {ω | jumpTime q Y E ω n ≤ s ∧ s < jumpTime q Y E ω (n + 1)}

omit [MeasurableSpace σ] [MeasurableSpace Ω] in
private lemma stepTime (q : σ → σ → ℝ) (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    jumpTime q Y E ω (n + 1) = jumpTime q Y E ω n + E n ω / holdRate q (Y n ω) :=
  Finset.sum_range_succ _ _

variable [Countable σ] [MeasurableSingletonClass σ]

private lemma timeMeas (h : IsJumpHold q P Y E) (n : ℕ) :
    AEMeasurable (fun ω => jumpTime q Y E ω n) P := by
  refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
  exact (h.2.2.2.1 i).aemeasurable.div
    (((measurable_of_countable (holdRate q)).comp (h.2.1 i)).aemeasurable)

private lemma activeMeas (h : IsJumpHold q P Y E) (n : ℕ) (s : ℝ) :
    NullMeasurableSet (active q Y E n s) P :=
  (nullMeasurableSet_le (timeMeas h n) aemeasurable_const).inter
    (nullMeasurableSet_lt aemeasurable_const (timeMeas h (n + 1)))

private lemma activeMassMeas (h : IsJumpHold q P Y E) (n : ℕ) (A : Set Ω) :
    Measurable (fun s => P (A ∩ active q Y E n s)) := by
  let _ := h.1
  let U := fun ω => (jumpTime q Y E ω n, jumpTime q Y E ω (n + 1))
  have hu : AEMeasurable U (P.restrict A) :=
    ((timeMeas h n).prodMk (timeMeas h (n + 1))).restrict
  have hm : Measurable (fun s => (P.restrict A).map U {p | p.1 ≤ s ∧ s < p.2}) :=
    measurable_measure_prodMk_left (s := {x : ℝ × ℝ × ℝ | x.2.1 ≤ x.1 ∧ x.1 < x.2.2})
      ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd)))
  convert hm using 1
  funext s
  rw [Measure.map_apply_of_aemeasurable hu (s := {p | p.1 ≤ s ∧ s < p.2})
    ((measurableSet_le measurable_fst
    measurable_const).inter (measurableSet_lt measurable_const measurable_snd))]
  change _ = P.restrict A (active q Y E n s)
  rw [Measure.restrict_apply₀
    ((activeMeas h n s).mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)),
    inter_comm]

-- On a fixed prefix the arrival time depends only on earlier clocks. Independence from
-- the whole chain lets us use the same clock calculation with or without the next state.
omit [Countable σ] in
private lemma prefixBalance (h : IsJumpHold q P Y E) (hr : ∀ x, 0 < holdRate q x)
    (n : ℕ) (y : Fin (n + 1) → σ) (z : σ) (t : ℝ) :
    P ({ω | prefixAt Y n ω = y ∧ Y (n + 1) ω = z} ∩ {ω | jumpTime q Y E ω (n + 1) ≤ t}) =
      ENNReal.ofReal (jumpProb q (y (Fin.last n)) z) *
        ENNReal.ofReal (holdRate q (y (Fin.last n))) *
        ∫⁻ s in Icc 0 t, P ({ω | prefixAt Y n ω = y} ∩ active q Y E n s) := by
  let _ := h.1
  let T := fun ω => arrival q y (fun i => E i ω)
  let r := holdRate q (y (Fin.last n))
  let S := fun ω => T ω + E n ω / r
  have hT : AEMeasurable T P := Finset.aemeasurable_fun_sum _ fun i _ =>
    (h.2.2.2.1 i).aemeasurable.div aemeasurable_const
  have hn : ∀ᵐ ω ∂P, 0 ≤ T ω := (clocksPos h).mono fun ω hω =>
    Finset.sum_nonneg fun i _ => div_nonneg (hω i) (hr _).le
  have hi := h.2.2.2.2.2.symm.comp
    (φ := fun u : ℕ → σ => ((fun i : Fin (n + 1) => u i), u (n + 1)))
    (ψ := fun e : ℕ → ℝ => (arrival q y e, arrival q y e + e n / r))
    (by fun_prop) (by unfold arrival; fun_prop)
  have heq (ω : Ω) (hy : prefixAt Y n ω = y) : jumpTime q Y E ω (n + 1) = S ω := by
    have hy' : Y n ω = y (Fin.last n) := congrFun hy (Fin.last n)
    rw [stepTime, arrival_eq hy, hy']
  have he : P ({ω | prefixAt Y n ω = y ∧ Y (n + 1) ω = z} ∩
      {ω | jumpTime q Y E ω (n + 1) ≤ t}) =
      P {ω | prefixAt Y n ω = y ∧ Y (n + 1) ω = z} * P {ω | S ω ≤ t} := by
    have aux := hi.measure_inter_preimage_eq_mul {(y, z)} {p | p.2 ≤ t}
      (measurableSet_singleton _) (measurableSet_le measurable_snd measurable_const)
    simp only [preimage, Function.comp_apply, mem_singleton_iff, Prod.mk.injEq,
      mem_ofPred_eq] at aux
    refine Eq.trans (congrArg P ?_) aux
    change _ = {ω | prefixAt Y n ω = y ∧ Y (n + 1) ω = z} ∩ {ω | S ω ≤ t}
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    intro hy
    rw [heq ω hy.1]
  have ho (s : ℝ) : P ({ω | prefixAt Y n ω = y} ∩ active q Y E n s) =
      P {ω | prefixAt Y n ω = y} * P {ω | T ω ≤ s ∧ s < S ω} := by
    refine Eq.trans (congrArg P ?_) (hi.measure_inter_preimage_eq_mul {p | p.1 = y}
      {p | p.1 ≤ s ∧ s < p.2} (measurable_fst (measurableSet_singleton _))
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd)))
    change _ = {ω | prefixAt Y n ω = y} ∩ {ω | T ω ≤ s ∧ s < S ω}
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff, active]
    intro hy
    rw [heq ω hy, arrival_eq hy]
  rw [he, prefixStep h]
  simp_rw [ho]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _)]
  have hc : P {ω | S ω ≤ t} = ENNReal.ofReal r *
      ∫⁻ s in Icc 0 t, P {ω | T ω ≤ s ∧ s < S ω} :=
    clockBalance hT hn (h.2.2.2.1 n) (arrival_indep h y) (hr _) t
  rw [hc]
  unfold r
  ac_rfl

private lemma fiberSum {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {V : Ω → ι} (hv : Measurable V) (f : ι → ℝ≥0∞) (A : Set Ω) :
    ∫⁻ ω in A, f (V ω) ∂P = ∑' i, f i * P ({ω | V ω = i} ∩ A) := by
  rw [← lintegral_map (measurable_of_countable f) hv, lintegral_countable']
  refine tsum_congr fun i => ?_
  rw [Measure.map_apply hv (measurableSet_singleton _),
    Measure.restrict_apply (hv (measurableSet_singleton _))]
  rfl

private lemma occupancySum (h : IsJumpHold q P Y E) (f : σ → ℝ≥0∞) (n : ℕ) (s : ℝ) :
    ∫⁻ ω in active q Y E n s, f (Y n ω) ∂P =
      ∑' y : Fin (n + 1) → σ, f (y (Fin.last n)) * P ({ω | prefixAt Y n ω = y} ∩
        active q Y E n s) :=
  fiberSum (V := prefixAt Y n) (Measurable.of_eval fun i => h.2.1 i)
    (fun y => f (y (Fin.last n))) _

private lemma occupancyMeas (h : IsJumpHold q P Y E) (f : σ → ℝ≥0∞) (n : ℕ) :
    Measurable (fun s => ∫⁻ ω in active q Y E n s, f (Y n ω) ∂P) := by
  simp_rw [occupancySum h]
  exact Measurable.tsum fun _ => measurable_const.mul (activeMassMeas h n _)

private lemma stepBalance (h : IsJumpHold q P Y E) (hr : ∀ x, 0 < holdRate q x)
    (g : σ → σ → ℝ≥0∞) (f : σ → ℝ≥0∞)
    (hf : ∀ x, ∑' z, g x z * (ENNReal.ofReal (jumpProb q x z) * ENNReal.ofReal (holdRate q x)) =
      f x) (n : ℕ) (t : ℝ) :
    ∫⁻ ω in {ω | jumpTime q Y E ω (n + 1) ≤ t}, g (Y n ω) (Y (n + 1) ω) ∂P =
      ∫⁻ s in Icc 0 t, ∫⁻ ω in active q Y E n s, f (Y n ω) ∂P := by
  let V := fun ω => (prefixAt Y n ω, Y (n + 1) ω)
  have hv : Measurable V := (Measurable.of_eval fun i : Fin (n + 1) =>
    h.2.1 i).prodMk (h.2.1 _)
  refine (fiberSum hv (fun p => g (p.1 (Fin.last n)) p.2) _).trans ?_
  rw [tsum_prod (f := fun (y : Fin (n + 1) → σ) (z : σ) =>
    g (y (Fin.last n)) z * P ({ω | V ω = (y, z)} ∩ {ω | jumpTime q Y E ω (n + 1) ≤ t}))]
  simp only [V, Prod.mk.injEq]
  simp_rw [occupancySum h]
  rw [lintegral_tsum]
  swap
  · exact fun _ => (measurable_const.mul (activeMassMeas h n _)).aemeasurable
  refine tsum_congr fun y => ?_
  simp_rw [prefixBalance h hr, ← mul_assoc (g _ _) (_ * _) _, ENNReal.tsum_mul_right, hf]
  rw [lintegral_const_mul _ (activeMassMeas h n _)]

omit [Countable σ] [MeasurableSingletonClass σ] in
private lemma monoTimes (h : IsJumpHold q P Y E) (hr : ∀ x, 0 < holdRate q x) :
    ∀ᵐ ω ∂P, Monotone (jumpTime q Y E ω) := by
  filter_upwards [clocksPos h] with ω hω
  exact monotone_nat_of_le_succ fun n => by
    rw [stepTime]
    exact le_add_of_nonneg_right (div_nonneg (hω n) (hr _).le)

omit [MeasurableSpace σ] [MeasurableSpace Ω] [Countable σ] [MeasurableSingletonClass σ] in
private lemma activeIndex {ω : Ω} (hm : Monotone (jumpTime q Y E ω))
    (ht : Tendsto (jumpTime q Y E ω) atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    ∃ n, stateAt q Y E ω s = Y n ω ∧ ∀ m, ω ∈ active q Y E m s ↔ m = n := by
  classical
  have hex : ∃ m, s < jumpTime q Y E ω m := (ht.eventually (eventually_gt_atTop s)).exists
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun hz => by
    have h := Nat.find_spec hex
    rw [hz] at h
    simp [jumpTime, not_lt.mpr hs] at h
  have hx : ∃ n, jumpTime q Y E ω n ≤ s ∧ s < jumpTime q Y E ω (n + 1) := by
    refine ⟨Nat.find hex - 1, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
    rw [Nat.sub_add_cancel hpos]
    exact Nat.find_spec hex
  refine ⟨Nat.find hx, by simp [stateAt, hx], fun m => ⟨fun h => ?_, ?_⟩⟩
  · have hn := Nat.find_spec hx
    exact le_antisymm (not_lt.mp fun hlt => hn.2.not_ge ((hm hlt).trans h.1))
      (Nat.find_min' hx h)
  · rintro rfl
    exact Nat.find_spec hx

omit [Countable σ] [MeasurableSingletonClass σ] in
private lemma stateSum (h : IsJumpHold q P Y E) (hr : ∀ x, 0 < holdRate q x)
    (ht : ∀ᵐ ω ∂P, Tendsto (jumpTime q Y E ω) atTop atTop) (f : σ → ℝ≥0∞)
    {s : ℝ} (hs : 0 ≤ s) :
    (fun ω => f (stateAt q Y E ω s)) =ᵐ[P]
      fun ω => ∑' n, (active q Y E n s).indicator (fun v => f (Y n v)) ω := by
  filter_upwards [monoTimes h hr, ht] with ω hm hω
  obtain ⟨n, he, hn⟩ := activeIndex hm hω hs
  rw [tsum_eq_single n fun m hmn => indicator_of_notMem (mt (hn m).mp hmn) _,
    indicator_of_mem ((hn n).mpr rfl), he]

private lemma stateMeanSum (h : IsJumpHold q P Y E) (hr : ∀ x, 0 < holdRate q x)
    (ht : ∀ᵐ ω ∂P, Tendsto (jumpTime q Y E ω) atTop atTop) (f : σ → ℝ≥0∞)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ ω, f (stateAt q Y E ω s) ∂P = ∑' n, ∫⁻ ω in active q Y E n s, f (Y n ω) ∂P := by
  rw [lintegral_congr_ae (stateSum h hr ht f hs), lintegral_tsum]
  · exact tsum_congr fun n => lintegral_indicator₀ (activeMeas h n s) _
  · exact fun n => ((measurable_of_countable f).comp (h.2.1 n)).aemeasurable.indicator₀
      (activeMeas h n s)

private lemma stateMeas (h : IsJumpHold q P Y E) (hr : ∀ x, 0 < holdRate q x)
    (ht : ∀ᵐ ω ∂P, Tendsto (jumpTime q Y E ω) atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    AEMeasurable (fun ω => stateAt q Y E ω s) P := by
  apply aemeasurable_to_countable'
  intro x
  have hm : NullMeasurableSet (⋃ n, active q Y E n s ∩ {ω | Y n ω = x}) P :=
    .iUnion fun n => (activeMeas h n s).inter
      ((h.2.1 n) (measurableSet_singleton x)).nullMeasurableSet
  apply hm.congr
  filter_upwards [monoTimes h hr, ht] with ω hω htω
  obtain ⟨n, he, hn⟩ := activeIndex hω htω hs
  simp [hn, he]

private def paid (q : σ → σ → ℝ) (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ) (g : σ → σ → ℝ≥0∞)
    (t : ℝ) (ω : Ω) := ∑' n, {v | jumpTime q Y E v (n + 1) ≤ t}.indicator
      (fun v => g (Y n v) (Y (n + 1) v)) ω

private lemma paidTermMeas (h : IsJumpHold q P Y E) (g : σ → σ → ℝ≥0∞) (t : ℝ) (n : ℕ) :
    AEMeasurable ({v | jumpTime q Y E v (n + 1) ≤ t}.indicator
      (fun v => g (Y n v) (Y (n + 1) v))) P :=
  ((measurable_of_countable (Function.uncurry g)).comp
    ((h.2.1 n).prodMk (h.2.1 (n + 1)))).aemeasurable.indicator₀
      (nullMeasurableSet_le (timeMeas h _) aemeasurable_const)

-- Nonnegative rewards allow both countable summations without an integrability
-- assumption on the number of open-loop reactions.
private lemma paidBalance (h : IsJumpHold q P Y E) (hr : ∀ x, 0 < holdRate q x)
    (ht : ∀ᵐ ω ∂P, Tendsto (jumpTime q Y E ω) atTop atTop)
    (g : σ → σ → ℝ≥0∞) (f : σ → ℝ≥0∞)
    (hf : ∀ x, ∑' z, g x z * (ENNReal.ofReal (jumpProb q x z) * ENNReal.ofReal (holdRate q x)) =
      f x) (t : ℝ) :
    ∫⁻ ω, paid q Y E g t ω ∂P = ∫⁻ s in Icc 0 t, ∫⁻ ω, f (stateAt q Y E ω s) ∂P := by
  unfold paid
  rw [lintegral_tsum (paidTermMeas h g t)]
  calc
    _ = ∑' n, ∫⁻ s in Icc 0 t, ∫⁻ ω in active q Y E n s, f (Y n ω) ∂P := by
      refine tsum_congr fun n => ?_
      rw [lintegral_indicator₀ (nullMeasurableSet_le (timeMeas h _) aemeasurable_const)]
      exact stepBalance h hr g f hf n t
    _ = _ := by
      rw [← lintegral_tsum (fun n => (occupancyMeas h f n).aemeasurable)]
      refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      exact (stateMeanSum h hr ht f hs.1).symm

omit [MeasurableSpace σ] [MeasurableSpace Ω] [Countable σ] [MeasurableSingletonClass σ] in
private lemma paid_eq_sum (g : σ → σ → ℝ≥0∞) {ω : Ω} {n : ℕ} {t : ℝ}
    (hm : Monotone (jumpTime q Y E ω)) (hn : ω ∈ active q Y E n t) :
    paid q Y E g t ω = ∑ i ∈ Finset.range n, g (Y i ω) (Y (i + 1) ω) := by
  unfold paid
  rw [tsum_eq_sum (s := Finset.range n)]
  · exact Finset.sum_congr rfl fun i hi => indicator_of_mem
      ((hm (Finset.mem_range.mp hi)).trans hn.1 : jumpTime q Y E ω (i + 1) ≤ t) _
  · intro i hi
    apply indicator_of_notMem
    have hni := le_of_not_gt (mt Finset.mem_range.mpr hi)
    exact not_le.mpr (hn.2.trans_le (hm (Nat.succ_le_succ hni)))

-- Positive part of the increment of a - b; exchanging the arguments gives its loss.
private def gain (a b : σ → ℕ) (x y : σ) : ℝ≥0∞ := ↑(a y + b x - (a x + b y))

omit [MeasurableSpace σ] [MeasurableSpace Ω] [Countable σ] [MeasurableSingletonClass σ]
  [DecidableEq σ] in
private lemma telescope (a b : σ → ℕ) (v : ℕ → σ) (n : ℕ) :
    (a (v 0) : ℝ≥0∞) + b (v n) + (∑ i ∈ Finset.range n, gain a b (v i) (v (i + 1))) =
      a (v n) + b (v 0) + (∑ i ∈ Finset.range n, gain b a (v i) (v (i + 1))) := by
  unfold gain
  norm_cast
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; omega

end Paths

section Balance

variable {σ Ω : Type} [MeasurableSpace σ] [DecidableEq σ] [Countable σ]
  [MeasurableSingletonClass σ] [MeasurableSpace Ω] {q : σ → σ → ℝ} {P : Measure Ω}
  {Y : ℕ → Ω → σ} {E : ℕ → Ω → ℝ} {x₀ : σ}

private def meanN (P : Measure Ω) (X : Ω → σ) (f : σ → ℕ) : ℝ≥0∞ := ∫⁻ ω, ↑(f (X ω)) ∂P

-- Expected increment balance, with subtraction deferred until all terms are finite.
private lemma drift (h : IsJumpHold q P Y E) (hr : ∀ x, 0 < holdRate q x)
    (ht : ∀ᵐ ω ∂P, Tendsto (jumpTime q Y E ω) atTop atTop) (hi : ∀ᵐ ω ∂P, Y 0 ω = x₀)
    (a b c : σ → ℕ) (μ θ : ℝ≥0∞) (hθ : θ ≠ ∞)
    (ha : ∀ x, ∑' z, gain a b x z *
      (ENNReal.ofReal (jumpProb q x z) * ENNReal.ofReal (holdRate q x)) = μ)
    (hb : ∀ x, ∑' z, gain b a x z *
      (ENNReal.ofReal (jumpProb q x z) * ENNReal.ofReal (holdRate q x)) = θ * c x)
    {t : ℝ} (ht₀ : 0 ≤ t) :
    (a x₀ : ℝ≥0∞) + meanN P (fun ω => stateAt q Y E ω t) b + μ * ENNReal.ofReal t =
      meanN P (fun ω => stateAt q Y E ω t) a + b x₀ +
        θ * ∫⁻ s in Icc 0 t, meanN P (fun ω => stateAt q Y E ω s) c := by
  let _ := h.1
  let X := fun ω => stateAt q Y E ω t
  have path : (fun ω => (a x₀ : ℝ≥0∞) + b (X ω) + paid q Y E (gain a b) t ω) =ᵐ[P]
      fun ω => (a (X ω) : ℝ≥0∞) + b x₀ + paid q Y E (gain b a) t ω := by
    filter_upwards [monoTimes h hr, ht, hi] with ω hm hn hs
    obtain ⟨n, he, hmem⟩ := activeIndex hm hn ht₀
    have hact := (hmem n).mpr rfl
    unfold X
    rw [he, ← hs, paid_eq_sum _ hm hact, paid_eq_sum _ hm hact]
    exact telescope a b (fun i => Y i ω) n
  have hm (f : σ → ℕ) : AEMeasurable (fun ω => (f (X ω) : ℝ≥0∞)) P :=
    (measurable_of_countable (fun x => (f x : ℝ≥0∞))).comp_aemeasurable (stateMeas h hr ht ht₀)
  have eq := lintegral_congr_ae path
  rw [lintegral_add_left' (f := fun ω => (a x₀ : ℝ≥0∞) + b (X ω))
      (aemeasurable_const.add (hm b)),
    lintegral_add_left' (f := fun ω => (a (X ω) : ℝ≥0∞) + b x₀)
      ((hm a).add aemeasurable_const),
    lintegral_add_left measurable_const, lintegral_add_right _ measurable_const,
    paidBalance h hr ht _ (fun _ => μ) ha, paidBalance h hr ht _ (fun x => θ * c x) hb] at eq
  simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, lintegral_const_mul' θ _ hθ] at eq
  exact eq

end Balance

section Moments

variable {Ω σ : Type} [MeasurableSpace Ω] [MeasurableSpace σ] [Countable σ]
  [MeasurableSingletonClass σ] {P : Measure Ω} {X : Ω → σ} {M : ℝ≥0∞}

omit [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ] in
private lemma mean_bound (f : σ → ℕ) (hm : ∫⁻ ω, (f (X ω) : ℝ≥0∞) ^ 2 ∂P ≤ M) :
    meanN P X f ≤ M := by
  refine le_trans (lintegral_mono fun ω => ?_) hm
  change (f (X ω) : ℝ≥0∞) ≤ (f (X ω) : ℝ≥0∞) ^ 2
  norm_cast
  exact Nat.le_self_pow (by decide) _

private lemma realMean (hX : AEMeasurable X P) (f : σ → ℕ) :
    ∫ ω, (f (X ω) : ℝ) ∂P = (meanN P X f).toReal := by
  have hm := (measurable_of_countable (fun x => (f x : ℝ≥0∞))).comp_aemeasurable hX
  simpa only [meanN, Function.comp_apply, ENNReal.toReal_natCast] using
    integral_toReal hm (Eventually.of_forall fun _ => ENNReal.natCast_lt_top _)

-- A finite set captures the mean up to a second-moment term and its missing mass.
private lemma finiteApprox [IsProbabilityMeasure P] (hX : AEMeasurable X P) (f : σ → ℕ)
    (hM : M ≠ ∞) (hm : ∫⁻ ω, (f (X ω) : ℝ≥0∞) ^ 2 ∂P ≤ M) (F : Finset σ) (C : ℝ) :
    let p := fun x => (P {ω | X ω = x}).toReal
    let m := ∑ x ∈ F, p x * f x
    m ≤ (meanN P X f).toReal ∧
      C * ((meanN P X f).toReal - m) ≤ M.toReal + C ^ 2 * (1 - ∑ x ∈ F, p x) := by
  classical
  let u := fun ω => (f (X ω) : ℝ)
  let v := fun ω => (f (X ω) : ℝ≥0∞)
  have hv : AEMeasurable v P :=
    (measurable_of_countable (fun x => (f x : ℝ≥0∞))).comp_aemeasurable hX
  have hu : Integrable u P := by
    simpa only [v, ENNReal.toReal_natCast] using
      (integrable_toReal_iff hv (Eventually.of_forall fun _ => ENNReal.natCast_ne_top _)).2
        (ne_top_of_le_ne_top hM (mean_bound f hm))
  have hv2 : AEMeasurable (fun ω => v ω ^ 2) P := hv.pow_const 2
  have hu2 : Integrable (fun ω => u ω ^ 2) P := by
    simpa only [v, ENNReal.toReal_pow, ENNReal.toReal_natCast] using
      (integrable_toReal_iff hv2 (Eventually.of_forall fun _ => by unfold v; finiteness)).2
        (ne_top_of_le_ne_top hM hm)
  have hb : ∫ ω, u ω ^ 2 ∂P ≤ M.toReal := by
    have he := integral_toReal hv2 (Eventually.of_forall fun _ => by unfold v; finiteness)
    simp only [v, ENNReal.toReal_pow, ENNReal.toReal_natCast] at he
    exact he.trans_le (ENNReal.toReal_mono hM hm)
  let B (g : σ → ℝ) := fun ω => ∑ x ∈ F, {w | X w = x}.indicator (fun _ => g x) ω
  have hi (g : σ → ℝ) (x : σ) : Integrable ({w | X w = x}.indicator (fun _ => g x)) P :=
    (integrable_const _).indicator₀ (hX.nullMeasurableSet_preimage (measurableSet_singleton x))
  have hB (g : σ → ℝ) : Integrable (B g) P := integrable_finsetSum F fun x _ => hi g x
  have hI (g : σ → ℝ) : ∫ ω, B g ω ∂P = ∑ x ∈ F, (P {ω | X ω = x}).toReal * g x := by
    unfold B
    rw [integral_finsetSum _ (fun x _ => hi g x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator₀ (s := {ω | X ω = x})
      (hX.nullMeasurableSet_preimage (measurableSet_singleton x)),
      setIntegral_const, smul_eq_mul]
    rfl
  have hval (g : σ → ℝ) (ω : Ω) : B g ω = if X ω ∈ F then g (X ω) else 0 := by
    simp [B, indicator, Finset.sum_ite_eq]
  let g := fun x => (f x : ℝ)
  have hlo : ∫ ω, B g ω ∂P ≤ ∫ ω, u ω ∂P := by
    refine integral_mono (hB g) hu fun ω => ?_
    rw [hval]
    split <;> simp [u, g]
  have hhi : ∫ ω, C * (u ω - B g ω) ∂P ≤
      ∫ ω, u ω ^ 2 + C ^ 2 * (1 - B (fun _ => 1) ω) ∂P := by
    refine integral_mono ((hu.sub (hB g)).const_mul _)
      (hu2.add (((integrable_const _).sub (hB _)).const_mul _)) fun ω => ?_
    simp only [hval]
    split <;> simp [g, u]
    nlinarith [sq_nonneg (C - f (X ω))]
  rw [integral_const_mul, integral_sub hu (hB _), integral_add hu2
    (g := fun ω => C ^ 2 * (1 - B (fun _ => 1) ω))
    (((integrable_const _).sub (hB _)).const_mul _), integral_const_mul,
    integral_sub (integrable_const _) (hB _)] at hhi
  simp only [hI, u, realMean hX f, integral_const, probReal_univ, one_smul, mul_one] at hhi hlo
  exact ⟨hlo, hhi.trans (add_le_add_left hb _)⟩

-- Choose C large first, then a finite set of stationary mass close to one. On this
-- set the pointwise limits control the truncated means, so the full means are Cauchy.
private lemma meanLimit [IsProbabilityMeasure P] {Z : ℝ → Ω → σ} {π : σ → ℝ}
    (hZ : ∀ t, 0 ≤ t → AEMeasurable (Z t) P) (hp : HasSum π 1)
    (hl : ∀ x, Tendsto (fun t => (P {ω | Z t ω = x}).toReal) atTop (𝓝 (π x)))
    (f : σ → ℕ) (hM : M ≠ ∞) (hm : ∀ t, 0 ≤ t → ∫⁻ ω, (f (Z t ω) : ℝ≥0∞) ^ 2 ∂P ≤ M) :
    ∃ L, Tendsto (fun t => (meanN P (Z t) f).toReal) atTop (𝓝 L) := by
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  let C := 4 * (M.toReal + 1) / ε
  have hC : 0 < C := by unfold C; positivity
  have he : C * ε = 4 * (M.toReal + 1) := div_mul_cancel₀ _ hε.ne'
  have hsum : Tendsto (fun F : Finset σ => C ^ 2 * (1 - ∑ x ∈ F, π x)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul (C ^ 2)
  obtain ⟨F, hF⟩ := (hsum.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  let p := fun t x => (P {ω | Z t ω = x}).toReal
  let L := ∑ x ∈ F, π x * f x
  have hmass : Tendsto (fun t => C ^ 2 * (1 - ∑ x ∈ F, p t x)) atTop
      (𝓝 (C ^ 2 * (1 - ∑ x ∈ F, π x))) :=
    (tendsto_const_nhds.sub (tendsto_finsetSum F fun x _ => hl x)).const_mul _
  have hmean : Tendsto (fun t => ∑ x ∈ F, p t x * f x) atTop (𝓝 L) :=
    tendsto_finsetSum F fun x _ => (hl x).mul_const _
  refine ⟨Ioo (L - ε / 4) (L + ε / 2), ?_, fun x hx y hy => ?_⟩
  · change ∀ᶠ t in atTop, (meanN P (Z t) f).toReal ∈ _
    filter_upwards [eventually_ge_atTop 0, hmass.eventually (gt_mem_nhds hF),
      hmean.eventually (Ioo_mem_nhds (show L - ε / 4 < L by linarith)
        (show L < L + ε / 4 by linarith))] with t ht htail hclose
    obtain ⟨hlo, hhi⟩ := finiteApprox (hZ t ht) f hM (hm t ht) F C
    refine ⟨hclose.1.trans_le hlo, ?_⟩
    have hsmall : (meanN P (Z t) f).toReal - (∑ x ∈ F, p t x * f x) < ε / 4 := by
      apply lt_of_mul_lt_mul_left _ hC.le
      dsimp only [p] at *
      linarith
    linarith [hclose.2]
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

end Moments

section Limits

private lemma finiteWindow {F : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hF : ∀ s, 0 ≤ s → F s ≤ M) (t : ℝ) : (∫⁻ s in Icc 0 t, F s) ≠ ∞ := by
  have h : ∫⁻ s in Icc 0 t, F s ≤ ∫⁻ _ in Icc 0 t, M :=
    setLIntegral_mono' measurableSet_Icc fun s hs => hF s hs.1
  rw [setLIntegral_const, Real.volume_Icc] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top) h

-- Use moving unit windows rather than differentiating the time marginals.
private lemma movingWindow {F : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hF : ∀ s, 0 ≤ s → F s ≤ M) {L : ℝ} (hl : Tendsto (fun s => (F s).toReal) atTop (𝓝 L)) :
    Tendsto (fun t => (∫⁻ s in Icc 0 (t + 1), F s).toReal -
      (∫⁻ s in Icc 0 t, F s).toReal) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hl (ε / 2) (by positivity))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 0] with t ht h0
  let W := Ioc t (t + 1)
  have hv : volume W = 1 := by simp [W, Real.volume_Ioc]
  have ha : Icc 0 (t + 1) = Icc 0 t ∪ W := by
    ext s
    simp only [W, mem_Icc, mem_union, mem_Ioc]
    constructor
    · rintro ⟨hs, hs'⟩
      exact (le_or_gt s t).imp (fun h => ⟨hs, h⟩) (fun h => ⟨h, hs'⟩)
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  have hd : Disjoint (Icc 0 t) W := disjoint_left.mpr fun _ h k => k.1.not_ge h.2
  have hb (s : ℝ) (hs : s ∈ W) : L - ε / 2 < (F s).toReal ∧ (F s).toReal < L + ε / 2 := by
    have hh := hT s (ht.trans hs.1.le)
    rw [Real.dist_eq, abs_lt] at hh
    constructor <;> linarith [hh.1, hh.2]
  have hn (s : ℝ) (hs : s ∈ W) := ne_top_of_le_ne_top hM (hF s (h0.trans hs.1.le))
  have hlo : ∫⁻ _ in W, ENNReal.ofReal (L - ε / 2) ≤ ∫⁻ s in W, F s := by
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    exact (ENNReal.ofReal_le_ofReal (hb s hs).1.le).trans (ENNReal.ofReal_toReal (hn s hs)).le
  have hhi : ∫⁻ s in W, F s ≤ ∫⁻ _ in W, ENNReal.ofReal (L + ε / 2) := by
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    exact (ENNReal.ofReal_toReal (hn s hs)).symm.le.trans (ENNReal.ofReal_le_ofReal (hb s hs).2.le)
  rw [setLIntegral_const, hv, mul_one] at hlo hhi
  have hw := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
  have hl' := ENNReal.toReal_mono hw hlo
  have hL : 0 ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds hl
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  rw [ha, lintegral_union measurableSet_Ioc hd, ENNReal.toReal_add (finiteWindow hM hF t) hw,
    add_sub_cancel_left, Real.dist_eq, abs_lt]
  have aux : L - ε / 2 ≤ (ENNReal.ofReal (L - ε / 2)).toReal := by
    by_cases h : 0 ≤ L - ε / 2
    · exact (ENNReal.toReal_ofReal h).symm.le
    · exact (le_of_not_ge h).trans ENNReal.toReal_nonneg
  constructor <;> linarith

private lemma trackingLimit {A B F : ℝ → ℝ≥0∞} {M : ℝ≥0∞} {a b μ θ U V L : ℝ}
    (hM : M ≠ ∞)
    (hF : ∀ s, 0 ≤ s → F s ≤ M) (ha : Tendsto (fun s => (A s).toReal) atTop (𝓝 U))
    (hb : Tendsto (fun s => (B s).toReal) atTop (𝓝 V))
    (hf : Tendsto (fun s => (F s).toReal) atTop (𝓝 L)) (hθ : 0 < θ)
    (he : ∀ t, 0 ≤ t → a + (B t).toReal + μ * t =
      (A t).toReal + b + θ * (∫⁻ s in Icc 0 t, F s).toReal) : L = μ / θ := by
  have hs : Tendsto (fun t : ℝ => t + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hlim := (((ha.comp hs).sub ha).sub ((hb.comp hs).sub hb)).add
    ((movingWindow hM hF hf).const_mul θ)
  have hident : U - U - (V - V) + θ * L = μ := by
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Function.comp_apply]
    linarith [he t ht, he (t + 1) (by linarith)]
  apply (eq_div_iff hθ.ne').mpr
  linarith

end Limits

private abbrev Pop (d : ℕ) := (Fin (d + 1) → ℕ) × ℕ × ℕ

private def refStep (x : Pop d) : Pop d := (x.1, x.2.1 + 1, x.2.2)
private def senseStep (x : Pop d) : Pop d := (x.1, x.2.1, x.2.2 + 1)
private def z₁ (x : Pop d) := x.2.1
private def z₂ (x : Pop d) := x.2.2

section Rates

variable (net : OpenLoop d K) {μ θ η k : ℝ} (ℓ : Fin (d + 1))

private lemma ref_rate (x : Pop d) :
    closedLoopRate net μ θ η k ℓ x (refStep x) = μ := by
  have hn : x.2.1 + 1 ≠ x.2.1 - 1 := by omega
  have he : (x.2.1 + 1, x.2.2) ≠ x.2 := fun h => Nat.succ_ne_self _ (congrArg Prod.fst h)
  simp [closedLoopRate, refStep, hn, he]

private lemma sense_rate (x : Pop d) :
    closedLoopRate net μ θ η k ℓ x (senseStep x) = θ * x.1 ℓ := by
  have hn : x.2.2 + 1 ≠ x.2.2 - 1 := by omega
  have he : (x.2.1, x.2.2 + 1) ≠ x.2 := fun h => Nat.succ_ne_self _ (congrArg Prod.snd h)
  simp [closedLoopRate, senseStep, hn, he]

private lemma rate_pos (hμ : 0 < μ) (hθ : 0 < θ) (hη : 0 < η) (hk : 0 < k) (x : Pop d) :
    0 < totalRate (closedLoopRate net μ θ η k ℓ) x := by
  let q := closedLoopRate net μ θ η k ℓ
  let J := Finset.univ.image (fun j => (shift x.1 (net.ζ j), x.2))
  let S : Finset (Pop d) := insert (refStep x) (insert (senseStep x)
    (insert (x.1, x.2.1 - 1, x.2.2 - 1) (insert (Function.update x.1 0 (x.1 0 + 1), x.2) J)))
  have hs : Summable (fun y => if y = x then 0 else q x y) := by
    apply summable_of_ne_finset_zero (s := S)
    intro y hy
    simp only [S, Finset.mem_insert, not_or] at hy
    obtain ⟨hr, hm, hc, ha, hj⟩ := hy
    have hzero (j : Fin K) : y ≠ (shift x.1 (net.ζ j), x.2) := fun he =>
      hj (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, he.symm⟩)
    simp only [q, closedLoopRate, hzero, ite_false, Finset.sum_const_zero, show y ≠
      (x.1, x.2.1 + 1, x.2.2) from hr, show y ≠ (x.1, x.2.1, x.2.2 + 1) from hm,
      hc, ha, add_zero, ite_self]
  refine hs.tsum_pos (fun y => ?_) (refStep x) ?_
  · split
    · exact le_rfl
    unfold q closedLoopRate
    have hs' : 0 ≤ ∑ j, if y = (shift x.1 (net.ζ j), x.2) then net.prop j x.1 else 0 :=
      Finset.sum_nonneg fun j _ => ite_nonneg (net.prop_nonneg j _) le_rfl
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hs' (ite_nonneg hμ.le le_rfl))
      (ite_nonneg (by positivity) le_rfl)) (ite_nonneg (by positivity) le_rfl))
      (ite_nonneg (by positivity) le_rfl)
  · have hn : refStep x ≠ x := fun he => Nat.succ_ne_self _ (congrArg z₁ he)
    rw [ite_eq_right hn, show q x (refStep x) = μ from ref_rate net ℓ x]
    exact hμ

-- Away from the two synthesis reactions the controller difference cannot change:
-- comparison removes one of each, and has rate zero on either coordinate face.
private lemma other_gain (x y : Pop d) (hr : y ≠ refStep x) (hm : y ≠ senseStep x)
    (hp : closedLoopRate net μ θ η k ℓ x y ≠ 0) :
    gain z₁ z₂ x y = 0 ∧ gain z₂ z₁ x y = 0 := by
  by_cases h : y.2 = x.2
  · simp [gain, z₁, z₂, h]
  have hzero (v : Fin (d + 1) → ℕ) : y ≠ (v, x.2) := by
    intro he
    exact h (by rw [he])
  change y ≠ (x.1, x.2.1 + 1, x.2.2) at hr
  change y ≠ (x.1, x.2.1, x.2.2 + 1) at hm
  simp only [closedLoopRate, hzero, hr, hm, ite_false, Finset.sum_const_zero, zero_add,
    add_zero] at hp
  split at hp
  · subst y
    have ha : x.2.1 ≠ 0 := fun he => hp (by simp [he])
    have hb : x.2.2 ≠ 0 := fun he => hp (by simp [he])
    simp only [gain, z₁, z₂, Nat.cast_eq_zero]
    omega
  · contradiction

end Rates

private lemma gain_rate {q : Pop d → Pop d → ℝ} {x y : Pop d} (a b : Pop d → ℕ)
    (hq : 0 < totalRate q x) (hne : y ≠ x) (hy : gain a b x y = 1)
    (hz : ∀ z, z ≠ y → q x z ≠ 0 → gain a b x z = 0) :
    ∑' z, gain a b x z * (ENNReal.ofReal (jumpProb q x z) * ENNReal.ofReal (holdRate q x)) =
      ENNReal.ofReal (q x y) := by
  rw [tsum_eq_single y]
  · rw [hy, one_mul, jumpProb, holdRate, ite_eq_right hq.ne', ite_eq_right hne, ite_eq_right hq.ne',
      ← ENNReal.ofReal_mul' hq.le, div_mul_cancel₀ _ hq.ne']
  · intro z hzy
    by_cases hp : q x z = 0
    · simp [jumpProb, hq.ne', hp]
    · rw [hz z hzy hp, zero_mul]

private lemma controller_rates (net : OpenLoop d K) {μ θ η k : ℝ} (hθ : 0 < θ)
    (ℓ : Fin (d + 1)) (x : Pop d) (hq : 0 < totalRate (closedLoopRate net μ θ η k ℓ) x) :
    let q := closedLoopRate net μ θ η k ℓ
    (∑' z, gain z₁ z₂ x z * (ENNReal.ofReal (jumpProb q x z) * ENNReal.ofReal (holdRate q x))) =
      ENNReal.ofReal μ ∧
    (∑' z, gain z₂ z₁ x z * (ENNReal.ofReal (jumpProb q x z) * ENNReal.ofReal (holdRate q x))) =
      ENNReal.ofReal θ * x.1 ℓ := by
  have h1 : refStep x ≠ x := fun he => Nat.succ_ne_self _ (congrArg z₁ he)
  have h2 : senseStep x ≠ x := fun he => Nat.succ_ne_self _ (congrArg z₂ he)
  constructor
  · refine (gain_rate z₁ z₂ hq h1 ?_ ?_).trans ?_
    · simp only [gain, z₁, z₂, refStep, Nat.cast_eq_one]; omega
    · intro z hr hz
      by_cases hm : z = senseStep x
      · simp only [hm, gain, z₁, z₂, senseStep, Nat.cast_eq_zero]; omega
      exact (other_gain net ℓ x z hr hm hz).1
    · rw [ref_rate]
  · refine (gain_rate z₂ z₁ hq h2 ?_ ?_).trans ?_
    · simp only [gain, z₁, z₂, senseStep, Nat.cast_eq_one]; omega
    · intro z hm hz
      by_cases hr : z = refStep x
      · simp only [hr, gain, z₁, z₂, refStep, Nat.cast_eq_zero]; omega
      exact (other_gain net ℓ x z hr hm hz).2
    · rw [sense_rate, ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_natCast]

/-- **Set-point tracking under ergodicity** (Briat–Gupta–Khammash 2016, Theorem 1). Let `net` be
an open-loop network (propensities nonnegative, and positive only where the jump stays in
`ℕ^{d+1}`), let `μ, θ, η, k > 0`, and let `ℓ` be the regulated species. Suppose the
closed loop is ergodic on a state space `Λ`. Then every jump–hold realization of the closed loop
started at a state of `Λ` with uniformly bounded first- and second-order moments satisfies
`E[X_ℓ(t)] → μ/θ` as `t → ∞`.

Source: C. Briat, A. Gupta, M. Khammash, Cell Systems 2 (2016) 15–26, Theorem 1. -/
public theorem tendsto_expectation_of_isErgodic (net : OpenLoop d K) {μ θ η k : ℝ}
    (hμ : 0 < μ) (hθ : 0 < θ) (hη : 0 < η) (hk : 0 < k) (ℓ : Fin (d + 1))
    {Λ : Set ((Fin (d + 1) → ℕ) × ℕ × ℕ)} (herg : IsErgodic (closedLoopRate net μ θ η k ℓ) Λ)
    {x₀ : (Fin (d + 1) → ℕ) × ℕ × ℕ} (hx₀ : x₀ ∈ Λ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → (Fin (d + 1) → ℕ) × ℕ × ℕ} {E : ℕ → Ω → ℝ}
    (hY : IsJumpHold (closedLoopRate net μ θ η k ℓ) P Y E) (hY₀ : ∀ᵐ ω ∂P, Y 0 ω = x₀)
    (hmom : HasBoundedMoments (closedLoopRate net μ θ η k ℓ) P Y E) :
    Tendsto (fun t => ∫ ω, ((stateAt (closedLoopRate net μ θ η k ℓ) Y E ω t).1 ℓ : ℝ) ∂P)
      atTop (𝓝 (μ / θ)) := by
  let _ := hY.1
  let q := closedLoopRate net μ θ η k ℓ
  let X := fun (t : ℝ) (ω : Ω) => stateAt q Y E ω t
  let c := fun x : Pop d => x.1 ℓ
  have hq : ∀ x, 0 < totalRate q x := rate_pos net ℓ hμ hθ hη hk
  have hr : ∀ x, 0 < holdRate q x := fun x => by
    rw [holdRate, ite_eq_right (hq x).ne']
    exact hq x
  obtain ⟨π, hπ, he⟩ := herg
  obtain ⟨ht, hl⟩ := he x₀ hx₀ Ω P Y E hY hY₀
  have hX : ∀ t, 0 ≤ t → AEMeasurable (X t) P := fun _ hs => stateMeas hY hr ht hs
  obtain ⟨M, hM, hm⟩ := hmom
  have ma (s : ℝ) (hs : 0 ≤ s) : ∫⁻ ω, (z₁ (X s ω) : ℝ≥0∞) ^ 2 ∂P ≤ M := (hm s hs).2.1
  have mb (s : ℝ) (hs : 0 ≤ s) : ∫⁻ ω, (z₂ (X s ω) : ℝ≥0∞) ^ 2 ∂P ≤ M := (hm s hs).2.2
  have mc (s : ℝ) (hs : 0 ≤ s) : ∫⁻ ω, (c (X s ω) : ℝ≥0∞) ^ 2 ∂P ≤ M := (hm s hs).1 ℓ
  obtain ⟨U, hu⟩ := meanLimit hX hπ.2.1 hl z₁ hM.ne ma
  obtain ⟨V, hv⟩ := meanLimit hX hπ.2.1 hl z₂ hM.ne mb
  obtain ⟨L, hL⟩ := meanLimit hX hπ.2.1 hl c hM.ne mc
  have hF : ∀ s, 0 ≤ s → meanN P (X s) c ≤ M := fun s hs => mean_bound c (mc s hs)
  have htrack : L = μ / θ := by
    refine trackingLimit (a := z₁ x₀) (b := z₂ x₀) hM.ne hF hu hv hL hθ fun t ht₀ => ?_
    have hrate := fun x => controller_rates net hθ ℓ x (hq x)
    have heq := drift hY hr ht hY₀ z₁ z₂ c (ENNReal.ofReal μ) (ENNReal.ofReal θ)
      ENNReal.ofReal_ne_top (fun x => (hrate x).1) (fun x => (hrate x).2) ht₀
    have ha := ne_top_of_le_ne_top hM.ne (mean_bound z₁ (ma t ht₀))
    have hb := ne_top_of_le_ne_top hM.ne (mean_bound z₂ (mb t ht₀))
    have hw := finiteWindow hM.ne hF t
    have eq := congrArg ENNReal.toReal heq
    change ((z₁ x₀ : ℝ≥0∞) + meanN P (X t) z₂ + ENNReal.ofReal μ * ENNReal.ofReal t).toReal =
      (meanN P (X t) z₁ + z₂ x₀ + ENNReal.ofReal θ *
        ∫⁻ s in Icc 0 t, meanN P (X s) c).toReal at eq
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) hb, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add ha (by finiteness)] at eq
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ.le, ENNReal.toReal_ofReal hθ.le,
      ENNReal.toReal_ofReal ht₀, ENNReal.toReal_natCast] using eq
  rw [← htrack]
  refine hL.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht₀ using (realMean (hX t ht₀) c).symm

end

end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted
