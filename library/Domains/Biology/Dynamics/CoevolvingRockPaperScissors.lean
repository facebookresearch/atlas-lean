/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Replicator
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import MathlibExt.Analysis.ODE.BoundedFlow
import MathlibExt.Analysis.ODE.DivergenceFreeFlow
import MathlibExt.Dynamics.Ergodic.InvariantCoverRecurrence
import Domains.Biology.Dynamics.ReplicatorVolumeConservation
import Domains.Biology.Dynamics.ReplicatorUniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence of replicator dynamics with coevolving rock–paper–scissors payoffs

Log-ratios give a two-player polymatrix game on Euclidean space. Its two diagonal games
are skew-symmetric, so the log-coordinate field has zero divergence. It is bounded, and
the conserved weighted sum of the two logarithmic barriers bounds each log-ratio. Thus the
time-one map preserves volume on a countable cover of finite-measure sublevels.

Recurrence transfers to the independent affine coordinates because the smooth inverse chart
sends null sets to null sets. A converging recurrent orbit would have to be constant; the
weight equation then forces equal population coordinates. Already one such equality defines
a null hyperplane in log-ratio coordinates, without any rank assumption on the cyclic matrix.
-/

@[expose] public section

namespace WantedExt.Biology.CoevolvingRockPaperScissorsWanted

open Filter MeasureTheory Topology
open MathlibExt.Biology.Dynamics

/-- Joint state: the left coordinates are population frequencies `x`, the right ones are
payoff weights `w`. Each block is normalized separately. -/
abbrev State (n : ℕ) := (Fin n ⊕ Fin n) → ℝ

/-- Relative interior of the product of the two frequency simplexes. -/
def InInterior (n : ℕ) (z : State n) : Prop :=
  (∀ i, 0 < z i) ∧ (∑ i, z (Sum.inl i)) = 1 ∧ (∑ i, z (Sum.inr i)) = 1

/-- The perturbed cyclic payoff, for weights `w` and strength `μ`:
`payoff n μ w i j = μ (w i - w j) + [(j + 1) mod n = i] - [(i + 1) mod n = j]`
for `i, j ∈ {0, …, n - 1}`, where `[P]` is `1` if `P` holds and `0` otherwise.
For `n ≥ 3`, the two indicators are disjoint and give `1` when `j = i - 1` and `-1`
when `j = i + 1`, with indices modulo `n`. -/
def payoff (n : ℕ) (μ : ℝ) (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  μ * (w i - w j) + (if (j.val + 1) % n = i.val then 1 else 0) -
    (if (i.val + 1) % n = j.val then 1 else 0)

/-- Autonomous fitness on the joint state. Both blocks have zero weighted mean, by
antisymmetry, so `Replicator.IsSolution (jointFitness n μ)` gives exactly
`xᵢ' = xᵢ ∑ⱼ Pʷᵢⱼ xⱼ` and `wᵢ' = wᵢ ∑ⱼ wⱼ (xⱼ - xᵢ)`.
The joint total frequency is two; `Replicator.IsSolution` imposes no normalization. -/
def jointFitness (n : ℕ) (μ : ℝ) (z : State n) : (Fin n ⊕ Fin n) → ℝ
  | Sum.inl i => ∑ j, payoff n μ (fun k => z (Sum.inr k)) i j * z (Sum.inl j)
  | Sum.inr i => ∑ j, z (Sum.inr j) * (z (Sum.inl j) - z (Sum.inl i))

/-- Independent simplex coordinates: append the remaining frequency `1 - ∑ᵢ uᵢ`. -/
def simplexChart (n : ℕ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.lastCases (1 - ∑ i, u i) u

/-- The affine chart for both simplexes, with `2n` independent real coordinates. -/
def jointChart (n : ℕ) (u : (Fin n → ℝ) × (Fin n → ℝ)) : State (n + 1) :=
  Sum.elim (simplexChart n u.1) (simplexChart n u.2)

/-- Relative-dimensional Lebesgue measure on the product of simplex interiors: push
forward `2n`-dimensional coordinate volume restricted to strictly positive frequencies.
This differs from induced Euclidean volume only by a positive constant, hence has the
same null sets; ambient volume in `2(n + 1)` coordinates would make the claim vacuous. -/
noncomputable def relativeVolume (n : ℕ) : Measure (State (n + 1)) :=
  Measure.map (jointChart n)
    (volume.restrict {u : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, 0 < jointChart n u i})

private theorem skew_sum {ι : Type*} [Fintype ι] (a : ι → ι → ℝ)
    (ha : ∀ i j, a i j = -a j i) : ∑ i, ∑ j, a i j = 0 := by
  have h : ∑ i, ∑ j, a i j = -(∑ i, ∑ j, a i j) := calc
    _ = ∑ i, ∑ j, -a j i := Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ha i j
    _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  linarith

private theorem popMean_zero {n : ℕ} (μ : ℝ) (z : State n) :
    ∑ i, z (.inl i) * jointFitness n μ z (.inl i) = 0 := by
  simp only [jointFitness, Finset.mul_sum]
  apply skew_sum
  intro i j
  simp only [payoff]
  ring

private theorem weightMean_zero {n : ℕ} (μ : ℝ) (z : State n) :
    ∑ i, z (.inr i) * jointFitness n μ z (.inr i) = 0 := by
  simp only [jointFitness, Finset.mul_sum]
  apply skew_sum
  intro i j
  ring

private theorem mean_zero {n : ℕ} (μ : ℝ) (z : State n) :
    Replicator.meanFitness (jointFitness n μ) z = 0 := by
  rw [Replicator.meanFitness, Fintype.sum_sum_type, popMean_zero, weightMean_zero, add_zero]

private theorem contDiff_fitness {n : ℕ} (μ : ℝ) : ContDiff ℝ 1 (jointFitness n μ) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  cases i <;> simp only [jointFitness, payoff] <;> fun_prop

private theorem block_deriv {n : ℕ} {μ : ℝ} {y : ℝ → State n}
    (hy : Replicator.IsSolution (jointFitness n μ) y) (i : Fin n ⊕ Fin n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ y s i) (y t i * jointFitness n μ (y t) i) t := by
  simpa only [mean_zero, sub_zero] using hy.hasDerivAt i t ht

private theorem const_forward {u : ℝ → ℝ} (h : ∀ s, 0 ≤ s → HasDerivAt u 0 s)
    {t : ℝ} (ht : 0 ≤ t) : u t = u 0 :=
  constant_of_has_deriv_right_zero (fun s hs ↦ (h s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (h s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

private theorem interior_forward {n : ℕ} {μ : ℝ} {y : ℝ → State n}
    (hy : Replicator.IsSolution (jointFitness n μ) y) (h0 : InInterior n (y 0))
    {t : ℝ} (ht : 0 ≤ t) : InInterior n (y t) := by
  refine ⟨fun i ↦ hy.pos_of_pos (contDiff_fitness μ).continuous (h0.1 i) ht, ?_, ?_⟩
  · refine Eq.trans (const_forward (u := fun s ↦ ∑ i, y s (.inl i)) ?_ ht) h0.2.1
    intro s hs
    simpa only [popMean_zero] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ block_deriv hy (.inl i) hs)
  · refine Eq.trans (const_forward (u := fun s ↦ ∑ i, y s (.inr i)) ?_ ht) h0.2.2
    intro s hs
    simpa only [weightMean_zero] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ block_deriv hy (.inr i) hs)

private theorem weight_fitness {n : ℕ} {μ : ℝ} {z : State n} (hz : InInterior n z) (i : Fin n) :
    jointFitness n μ z (.inr i) = (∑ j, z (.inr j) * z (.inl j)) - z (.inl i) := by
  simp only [jointFitness, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz.2.2, one_mul]

private theorem interior_chart (n : ℕ) (u : (Fin n → ℝ) × (Fin n → ℝ))
    (hu : ∀ i, 0 < jointChart n u i) : InInterior (n + 1) (jointChart n u) := by
  refine ⟨hu, ?_, ?_⟩ <;> rw [Fin.sum_univ_castSucc] <;> simp [jointChart, simplexChart]

open Domains.Biology.Dynamics.ReplicatorVolumeConservation

private abbrev LogSpace (n : ℕ) := CumulativePayoff Bool (fun _ ↦ n)

private def cyclic (n : ℕ) (i j : Fin (n + 1)) : ℝ :=
  (if (finRotate _ j) = i then 1 else 0) - (if (finRotate _ i) = j then 1 else 0)

private theorem cyclic_skew (n : ℕ) (i j : Fin (n + 1)) : cyclic n i j = -cyclic n j i := by
  simp [cyclic]

private theorem cyclic_row_sum (n : ℕ) (i : Fin (n + 1)) : ∑ j, cyclic n i j = 0 := by
  have h (j : Fin (n + 1)) : finRotate _ j = i ↔ j = (finRotate _).symm i :=
    (Equiv.eq_symm_apply _).symm
  simp only [cyclic, Finset.sum_sub_distrib, h, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_self]

private theorem rot_val (n : ℕ) (i : Fin (n + 1)) :
    (finRotate (n + 1) i).val = (i.val + 1) % (n + 1) := by
  rw [coe_finRotate]
  split_ifs with h
  · simp [h]
  · have hi := i.lt_last_iff_ne_last.mpr h
    exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)).symm

private theorem payoff_eq (n : ℕ) (μ : ℝ) (w : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    payoff (n + 1) μ w i j = μ * (w i - w j) + cyclic n i j := by
  simp only [payoff, cyclic, Fin.ext_iff, rot_val]
  ring

private def game (n : ℕ) (μ : ℝ) : PolymatrixGame Bool (fun _ ↦ n) where
  payoffs
    | false, false => cyclic n
    | false, true => fun i j ↦ if i = j then μ else 0
    | true, false => fun i j ↦ if i = j then -1 else 0
    | true, true => 0

private noncomputable def decode {n : ℕ} (u : LogSpace n) : State (n + 1) :=
  Sum.elim (fromCumulative u false) (fromCumulative u true)

private theorem decode_interior {n : ℕ} (u : LogSpace n) : InInterior (n + 1) (decode u) := by
  refine ⟨?_, sum_fromCumulative u false, sum_fromCumulative u true⟩
  rintro (j | j)
  · exact fromCumulative_pos u false j
  · exact fromCumulative_pos u true j

private theorem smooth_coord {n : ℕ} (b : Bool) (a : Fin (n + 1)) :
    ContDiff ℝ 1 (fun u : LogSpace n ↦ fromCumulative u b a) := by
  have hN : ContDiff ℝ 1 (fun u : LogSpace n ↦ normFactor u b) := by unfold normFactor; fun_prop
  induction a using Fin.cases with
  | zero =>
    simp only [fromCumulative_zero]
    exact contDiff_const.div hN fun u ↦ (normFactor_pos u b).ne'
  | succ k =>
    simp only [fromCumulative_succ]
    exact ((contDiff_apply ℝ (fun _ ↦ ℝ) (⟨b, k⟩ : Σ _ : Bool, Fin n)).exp).div hN
      fun u ↦ (normFactor_pos u b).ne'

private theorem log_field_smooth {n : ℕ} (μ : ℝ) :
    ContDiff ℝ 1 (cumulativeVectorField (game n μ)) := by
  refine contDiff_pi.mpr fun ⟨b, k⟩ ↦ ?_
  have h (a : Fin (n + 1)) : ContDiff ℝ 1
      (fun u : LogSpace n ↦ actionPayoff (game n μ) (fromCumulative u) b a) :=
    ContDiff.sum fun j _ ↦ ContDiff.sum fun i _ ↦ contDiff_const.mul (smooth_coord j i)
  exact (h k.succ).sub (h 0)

private theorem log_div_zero {n : ℕ} (μ : ℝ) : IsVolumeConservative (game n μ) := by
  apply (isVolumeConservative_iff_diagonal_equivZeroSum _).1.mpr
  intro b
  cases b with
  | false => exact ⟨cyclic n, 0, cyclic_skew n, by intro a b; simp [game]⟩
  | true => exact ⟨0, 0, by simp, by simp [game]⟩

private theorem payoff_left {n : ℕ} (μ : ℝ) (u : LogSpace n) (i : Fin (n + 1)) :
    actionPayoff (game n μ) (fromCumulative u) false i =
      (∑ j, cyclic n i j * fromCumulative u false j) + μ * fromCumulative u true i := by
  simp [actionPayoff, game, ite_mul, Finset.sum_ite_eq, add_comm]

private theorem payoff_right {n : ℕ} (μ : ℝ) (u : LogSpace n) (i : Fin (n + 1)) :
    actionPayoff (game n μ) (fromCumulative u) true i = -fromCumulative u false i := by
  simp [actionPayoff, game, ite_mul, Finset.sum_ite_eq]

private def cross {m : ℕ} (z : State m) : ℝ := ∑ j, z (.inr j) * z (.inl j)

private theorem pop_formula {n : ℕ} {z : State (n + 1)} (hz : InInterior (n + 1) z)
    (μ : ℝ) (i : Fin (n + 1)) : jointFitness (n + 1) μ z (.inl i) =
      (∑ j, cyclic n i j * z (.inl j)) + μ * (z (.inr i) - cross z) := by
  simp only [jointFitness, payoff_eq, cross, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, hz.2.1, mul_one]
  ring

private theorem sum_fits {n : ℕ} (μ : ℝ) {z : State (n + 1)} (hz : InInterior (n + 1) z) :
    (∑ i, jointFitness (n + 1) μ z (.inl i)) +
      μ * (∑ i, jointFitness (n + 1) μ z (.inr i)) = 0 := by
  have hc (j : Fin (n + 1)) : ∑ i, cyclic n i j = 0 := by
    simp_rw [show ∀ i, cyclic n i j = -cyclic n j i from fun i ↦ cyclic_skew _ _ _]
    rw [Finset.sum_neg_distrib, cyclic_row_sum, neg_zero]
  have hzero : (∑ i, ∑ j, cyclic n i j * z (.inl j)) = 0 := by
    rw [Finset.sum_comm]; simp only [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]
  simp only [pop_formula hz, Finset.sum_add_distrib, hzero, zero_add, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hz.2.2, weight_fitness hz, hz.2.1, cross]
  ring

private noncomputable def energy {m : ℕ} (μ : ℝ) (z : State m) : ℝ :=
  -(∑ i, Real.log (z (.inl i))) - μ * ∑ i, Real.log (z (.inr i))

private theorem energy_forward {n : ℕ} {μ : ℝ} {y : ℝ → State (n + 1)}
    (hy : Replicator.IsSolution (jointFitness (n + 1) μ) y) (hz : InInterior (n + 1) (y 0))
    {t : ℝ} (ht : 0 ≤ t) : energy μ (y t) = energy μ (y 0) := by
  apply const_forward (u := fun s ↦ energy μ (y s)) _ ht
  intro s hs
  have hpos := (interior_forward hy hz hs).1
  have hd (i) : HasDerivAt (fun r ↦ Real.log (y r i)) (jointFitness (n + 1) μ (y s) i) s := by
    convert (block_deriv hy i hs).log (hpos i).ne' using 1
    field_simp [(hpos i).ne']
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd (.inl i)).neg.sub
    ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd (.inr i)).const_mul μ)
  exact h.congr_deriv (by linarith [sum_fits μ (interior_forward hy hz hs)])

private theorem log_ratio {n : ℕ} (u : LogSpace n) (b : Bool) (k : Fin n) :
    Real.log (fromCumulative u b k.succ) - Real.log (fromCumulative u b 0) = u ⟨b, k⟩ := by
  rw [fromCumulative_succ, fromCumulative_zero,
    Real.log_div (Real.exp_pos _).ne' (normFactor_pos _ _).ne',
    Real.log_div one_ne_zero (normFactor_pos _ _).ne', Real.log_exp, Real.log_one]
  ring

private theorem decoded_deriv {n : ℕ} {μ : ℝ} {u : ℝ → LogSpace n} {t : ℝ}
    (hu : HasDerivAt u (cumulativeVectorField (game n μ) (u t)) t) :
    ∀ i, HasDerivAt (fun s ↦ decode (u s) i)
      (decode (u t) i * jointFitness (n + 1) μ (decode (u t)) i) t := by
  let idx (b : Bool) : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1) := if b then Sum.inr else Sum.inl
  have block (b : Bool) (a : Fin (n + 1)) : HasDerivAt (fun s ↦ fromCumulative (u s) b a)
      (fromCumulative (u t) b a * jointFitness (n + 1) μ (decode (u t)) (idx b a)) t := by
    let p (a : Fin (n + 1)) (s : ℝ) := fromCumulative (u s) b a
    let d (a : Fin (n + 1)) := deriv (p a) t
    let f (a : Fin (n + 1)) := jointFitness (n + 1) μ (decode (u t)) (idx b a)
    have hp (a : Fin (n + 1)) : HasDerivAt (p a) (d a) t := by
      have h := (smooth_coord (n := n) b a).differentiable one_ne_zero (u t)
      exact (h.comp t hu.differentiableAt).hasDerivAt
    have hd0 : ∑ i, d i = 0 := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hp i
      apply h.unique
      rw [show (fun s ↦ ∑ i, p i s) = fun _ ↦ 1 from funext fun s ↦ sum_fromCumulative (u s) b]
      exact hasDerivAt_const t _
    have hdiff (k : Fin n) : cumulativeVectorField (game n μ) (u t) ⟨b, k⟩ = f k.succ - f 0 := by
      cases b with
      | false =>
        change actionPayoff (game n μ) (fromCumulative (u t)) false k.succ -
          actionPayoff (game n μ) (fromCumulative (u t)) false 0 =
          jointFitness _ μ (decode (u t)) (.inl k.succ) - jointFitness _ μ (decode (u t)) (.inl 0)
        rw [payoff_left, payoff_left, pop_formula (decode_interior _),
          pop_formula (decode_interior _)]
        simp only [decode, Sum.elim_inl, Sum.elim_inr]
        ring
      | true =>
        change actionPayoff (game n μ) (fromCumulative (u t)) true k.succ -
          actionPayoff (game n μ) (fromCumulative (u t)) true 0 =
          jointFitness _ μ (decode (u t)) (.inr k.succ) - jointFitness _ μ (decode (u t)) (.inr 0)
        rw [payoff_right, payoff_right, weight_fitness (decode_interior _),
          weight_fitness (decode_interior _)]
        simp only [decode, Sum.elim_inl, Sum.elim_inr]
        ring
    have ratio (k : Fin n) : d k.succ / p k.succ t - d 0 / p 0 t = f k.succ - f 0 := by
      have h := ((hp k.succ).log (fromCumulative_pos _ _ _).ne').sub
        ((hp 0).log (fromCumulative_pos _ _ _).ne')
      rw [← hdiff]
      apply h.unique
      change HasDerivAt (fun s ↦ Real.log (p k.succ s) - Real.log (p 0 s)) _ t
      rw [show (fun s ↦ Real.log (p k.succ s) - Real.log (p 0 s)) =
        fun s ↦ u s ⟨b, k⟩ from funext fun s ↦ log_ratio (u s) b k]
      exact (hasDerivAt_pi.mp hu) ⟨b, k⟩
    let c := d 0 / p 0 t - f 0
    have heach (i) : d i = p i t * (f i + c) := by
      have hratio : d i / p i t = f i + c := by
        induction i using Fin.cases with
        | zero => dsimp [c]; ring
        | succ k => dsimp [c]; linarith [ratio k]
      have := (div_eq_iff (fromCumulative_pos (u t) b i).ne').mp hratio
      exact this.trans (mul_comm _ _)
    have havg : ∑ i, p i t * f i = 0 := by
      cases b
      · exact popMean_zero μ (decode (u t))
      · exact weightMean_zero μ (decode (u t))
    simp_rw [heach, mul_add] at hd0
    rw [Finset.sum_add_distrib, havg, zero_add, ← Finset.sum_mul, show (∑ i, p i t) = 1 from
      sum_fromCumulative (u t) b, one_mul] at hd0
    simpa only [heach a, hd0, add_zero] using hp a
  rintro (i | i)
  · exact block false i
  · exact block true i

private theorem block_le_one {m : ℕ} {z : State m} (hz : InInterior m z) (i) : z i ≤ 1 := by
  rcases i with i | i
  · exact (Finset.single_le_sum (f := fun j ↦ z (.inl j)) (fun j _ ↦ (hz.1 _).le)
      (Finset.mem_univ i)).trans_eq hz.2.1
  · exact (Finset.single_le_sum (f := fun j ↦ z (.inr j)) (fun j _ ↦ (hz.1 _).le)
      (Finset.mem_univ i)).trans_eq hz.2.2

private theorem energy_bounds {m : ℕ} {μ C : ℝ} (hμ : 0 < μ) {z : State m}
    (hz : InInterior m z) (hC : energy μ z ≤ C) (i) :
    -(C + C / μ) ≤ Real.log (z i) ∧ Real.log (z i) ≤ 0 := by
  have hn (j) := Real.log_nonpos (hz.1 j).le (block_le_one hz j)
  let d (i) := -Real.log (z i)
  have hpos (j) : 0 ≤ d j := neg_nonneg.mpr (hn j)
  let X := ∑ j, d (.inl j)
  let W := ∑ j, d (.inr j)
  have hX : 0 ≤ X := Finset.sum_nonneg fun j _ ↦ hpos (.inl j)
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ hpos (.inr j)
  have hsum : X + μ * W ≤ C := by simpa only [X, W, d, energy, Finset.sum_neg_distrib, mul_neg,
    ← sub_eq_add_neg] using hC
  have hXC : X ≤ C := (le_add_of_nonneg_right (mul_nonneg hμ.le hW)).trans hsum
  have hWC : W ≤ C / μ := (le_div_iff₀ hμ).mpr (by linarith only [hsum, hX, mul_comm μ W])
  have Cz := hX.trans hXC
  refine ⟨?_, hn i⟩
  rw [neg_le]; change d i ≤ _
  cases i with
  | inl i => exact (Finset.single_le_sum (f := fun j ↦ d (.inl j)) (fun _ _ ↦ hpos _)
      (Finset.mem_univ i)).trans (hXC.trans (le_add_of_nonneg_right (div_nonneg Cz hμ.le)))
  | inr i => exact (Finset.single_le_sum (f := fun j ↦ d (.inr j)) (fun _ _ ↦ hpos _)
      (Finset.mem_univ i)).trans (hWC.trans (le_add_of_nonneg_left Cz))

private theorem decode_cont {n : ℕ} : Continuous (decode (n := n)) := by
  apply continuous_pi
  rintro (i | i)
  · exact (smooth_coord (n := n) false i).continuous
  · exact (smooth_coord (n := n) true i).continuous

private theorem log_energy_cont {n : ℕ} (μ : ℝ) :
    Continuous (fun u : LogSpace n ↦ energy μ (decode u)) := by
  have h (i) : Continuous (fun u : LogSpace n ↦ Real.log (decode u i)) :=
    ((continuous_apply i).comp decode_cont).log fun u ↦ (decode_interior u).1 i |>.ne'
  exact (continuous_finsetSum _ fun i _ ↦ h (.inl i)).neg.sub
    ((continuous_finsetSum _ fun i _ ↦ h (.inr i)).const_mul μ)

private theorem log_sublevel {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    {u : LogSpace n | energy μ (decode u) ≤ k} ⊆ Metric.closedBall 0 (k + k / μ) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ k + k / μ by positivity)).mpr
  rintro ⟨b, i⟩
  have H (a : Fin (n + 1)) : -(k + k / μ : ℝ) ≤ Real.log (fromCumulative u b a) ∧
      Real.log (fromCumulative u b a) ≤ 0 := by
    cases b
    · exact energy_bounds hμ (decode_interior u) hu (.inl a)
    · exact energy_bounds hμ (decode_interior u) hu (.inr a)
  rw [Real.norm_eq_abs, ← log_ratio u b i, abs_le]
  constructor <;> linarith [H i.succ, H 0]

private theorem log_field_bounded {n : ℕ} (μ : ℝ) :
    ∃ C : ℝ, ∀ u : LogSpace n, ‖cumulativeVectorField (game n μ) u‖ ≤ C := by
  let field (p : Bool → Fin (n + 1) → ℝ) (a : Σ _ : Bool, Fin n) :=
    actionPayoff (game n μ) p a.1 a.2.succ - actionPayoff (game n μ) p a.1 0
  have hc : Continuous field := by
    apply continuous_pi
    intro a
    dsimp only [field, actionPayoff]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.image (hc.norm) :
    IsCompact ((fun p ↦ ‖field p‖) '' Set.Icc 0 (fun _ _ ↦ 1))).bddAbove
  refine ⟨C, fun u ↦ hC ⟨fromCumulative u, ?_, rfl⟩⟩
  refine ⟨fun b i ↦ (fromCumulative_pos u b i).le, fun b i ↦ ?_⟩
  exact (Finset.single_le_sum (f := fromCumulative u b) (fun j _ ↦ (fromCumulative_pos u b j).le)
    (Finset.mem_univ i)).trans_eq (sum_fromCumulative u b)

open Set MeasureTheory.Measure

private abbrev Chart (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

private instance chartHaar (n : ℕ) : IsAddHaarMeasure (volume : Measure (Chart n)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ))

private def pack (n : ℕ) : Chart n ≃ₗ[ℝ] LogSpace n where
  toFun p := fun ⟨b, i⟩ ↦ if b then p.2 i else p.1 i
  invFun u := (fun i ↦ u ⟨false, i⟩, fun i ↦ u ⟨true, i⟩)
  left_inv _ := rfl
  right_inv u := by funext ⟨b, i⟩; cases b <;> rfl
  map_add' p q := by funext ⟨b, i⟩; cases b <;> rfl
  map_smul' c p := by funext ⟨b, i⟩; cases b <;> rfl

private def project {n : ℕ} (z : State (n + 1)) : Chart n :=
  (fun i ↦ z (.inl i.castSucc), fun i ↦ z (.inr i.castSucc))

private theorem project_chart {n : ℕ} (a : Chart n) : project (jointChart n a) = a := by
  ext i <;> simp [project, jointChart, simplexChart]

private theorem chart_cont {n : ℕ} : Continuous (jointChart n) := by
  apply continuous_pi
  rintro (i | i) <;> induction i using Fin.lastCases <;>
    simp only [jointChart, Sum.elim_inl, Sum.elim_inr, simplexChart, Fin.lastCases_last,
      Fin.lastCases_castSucc] <;> fun_prop

private theorem decode_onto {n : ℕ} {z : State (n + 1)} (hz : InInterior (n + 1) z) :
    ∃ u : LogSpace n, decode u = z := by
  let f (b : Bool) (i : Fin (n + 1)) := if b then z (.inr i) else z (.inl i)
  let u : LogSpace n := fun ⟨b, k⟩ ↦ Real.log (f b k.succ / f b 0)
  have hf (b) : fromCumulative u b = f b := by
    apply fromCumulative_eq_of_log
    · intro i; cases b <;> exact hz.1 _
    · cases b
      · exact hz.2.1
      · exact hz.2.2
    · intro k; rfl
  refine ⟨u, ?_⟩
  funext i
  cases i with
  | inl i => exact congrFun (hf false) i
  | inr i => exact congrFun (hf true) i

private theorem ae_chart_of_ae_log {n : ℕ} {P : State (n + 1) → Prop}
    (h : ∀ᵐ u ∂(volume : Measure (Chart n)).map (pack n), P (decode u)) :
    ∀ᵐ z ∂relativeVolume n, P z := by
  have hd : Differentiable ℝ (pack n) := (pack n).toContinuousLinearEquiv.differentiable
  have h0 := ae_iff.mp (ae_of_ae_map hd.continuous.measurable.aemeasurable h)
  let g (a : Chart n) := project (decode (pack n a))
  have hg : Differentiable ℝ g := by
    apply Differentiable.prodMk
    · apply differentiable_pi.mpr
      intro i
      exact ((smooth_coord false i.castSucc).differentiable one_ne_zero).comp hd
    · apply differentiable_pi.mpr
      intro i
      exact ((smooth_coord true i.castSucc).differentiable one_ne_zero).comp hd
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hg.differentiableOn h0
  have hgood : ∀ᵐ a ∂volume, a ∉ g '' {a | ¬P (decode (pack n a))} := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  have hl : Function.LeftInverse project (jointChart n) := project_chart
  have he := (chart_cont (n := n)).measurableEmbedding hl.injective
  rw [relativeVolume, he.ae_map_iff]
  have hm : MeasurableSet {a : Chart n | ∀ i, 0 < jointChart n a i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      ((continuous_apply i).comp chart_cont).measurable
  apply (ae_restrict_iff' hm).mpr
  filter_upwards [hgood] with a ha hpos
  obtain ⟨u, hu⟩ := decode_onto (interior_chart _ _ hpos)
  by_contra hn
  apply ha
  refine ⟨(pack n).symm u, ?_, ?_⟩
  · simpa only [mem_ofPred_eq, LinearEquiv.apply_symm_apply, hu] using hn
  · simp only [g, LinearEquiv.apply_symm_apply, hu, project_chart]

private theorem decode_inj {n : ℕ} : Function.Injective (decode (n := n)) := by
  intro u v h
  funext ⟨b, i⟩
  rw [← log_ratio u b i, ← log_ratio v b i]
  cases b with
  | false =>
    change Real.log (decode u (.inl i.succ)) - Real.log (decode u (.inl 0)) = _
    rw [h]; rfl
  | true =>
    change Real.log (decode u (.inr i.succ)) - Real.log (decode u (.inr 0)) = _
    rw [h]; rfl

/-- For `n + 1 ≥ 3` strategies and perturbation strength `μ > 0`, almost every strictly
positive normalized initial population and payoff-weight pair has a global forward
trajectory, and every trajectory from that pair returns arbitrarily close to it at
arbitrarily large times. Every frequency stays bounded below by a positive constant,
so no strategy becomes extinct, and the trajectory does not converge to a fixed point
(indeed, it has no limit). Almost everywhere is relative to the simplex product.
The uniform population and uniform weights form an equilibrium, included in the null
exceptional set for the nonconvergence claim. The strategy restriction is explicit in
the source; the nonextinction formulation follows its bounded-orbit lemma.

Sources: T. Mai et al., "Cycles in Zero-Sum Differential Games and Biological Diversity",
ACM EC (2018), 339–350, https://doi.org/10.1145/3219166.3219227; T. Mai et al.,
"Rock-Paper-Scissors, Differential Games and Biological Diversity", arXiv:1710.11249
(2017), Definition 3.1, Theorem 3.1 and Lemma 3.2,
https://doi.org/10.48550/arXiv.1710.11249. -/
public theorem ae_recurrent_coevolvingRockPaperScissors (n : ℕ) (hn : 2 ≤ n)
    (μ : ℝ) (hμ : 0 < μ) :
    ∀ᵐ z ∂relativeVolume n, InInterior (n + 1) z ∧
      (∃ y : ℝ → State (n + 1),
        Replicator.IsSolution (jointFitness (n + 1) μ) y ∧ y 0 = z) ∧
      ∀ y : ℝ → State (n + 1),
        Replicator.IsSolution (jointFitness (n + 1) μ) y → y 0 = z →
        (∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, 0 ≤ t ∧ T < t ∧ dist (y t) z < ε) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t →
          InInterior (n + 1) (y t) ∧ ∀ i, δ ≤ y t i) ∧
        (∀ q : State (n + 1), ¬Tendsto y atTop (𝓝 q)) := by
  apply ae_chart_of_ae_log
  let ν : Measure (LogSpace n) := (volume : Measure (Chart n)).map (pack n)
  let F := cumulativeVectorField (game n μ)
  obtain ⟨B, hB⟩ := log_field_bounded (n := n) μ
  obtain ⟨φ, h0, hd, hadd⟩ := ODE.exists_global_flow_of_bounded
    (log_field_smooth (n := n) μ).locallyLipschitz hB
  have hbij (s : ℝ) : Function.Bijective (φ s) := by
    have hinv (r : ℝ) (u : LogSpace n) : φ (-r) (φ r u) = u := by simp [← hadd, h0]
    have hleft : Function.LeftInverse (φ (-s)) (φ s) := hinv s
    exact ⟨hleft.injective, fun u ↦ ⟨φ (-s) u, by simp [← hadd, h0]⟩⟩
  have hpres : MeasurePreserving (φ 1) ν ν := ODE.measurePreserving_of_trace_fderiv_eq_zero
    (log_field_smooth μ) (log_div_zero μ) h0 hd 1 (hbij 1) ν
  have hcont (s : ℝ) : Continuous (φ s) := by
    let θ : ℝ × LogSpace n → LogSpace n := Function.uncurry φ
    have hi : ∀ x ∈ (univ : Set (LogSpace n)), θ (0, x) = x := fun x _ ↦ h0 x
    have hs : ∀ x ∈ (univ : Set (LogSpace n)), IsIntegralCurveOn (fun t ↦ θ (t, x))
        (fun _ ↦ F) univ := fun x _ t _ ↦ (hd x t).hasDerivWithinAt
    exact Differentiable.continuous fun x ↦ (ODE.hasFDerivAt_solutions_initial isOpen_univ
      isOpen_univ isOpen_univ ordConnected_univ (log_field_smooth μ).contDiffOn (mapsTo_univ θ _)
      hi hs (mem_univ 0) (mem_univ s) (mem_univ x)).differentiableAt
  let Y (u : LogSpace n) (t : ℝ) := decode (φ t u)
  have hY0 (u) : Y u 0 = decode u := by simp [Y, h0]
  have hY (u) : Replicator.IsSolution (jointFitness (n + 1) μ) (Y u) := by
    constructor
    intro i s _
    rw [mean_zero, sub_zero]
    exact decoded_deriv (hd u s) i
  have hE (u) {t : ℝ} (ht : 0 ≤ t) : energy μ (Y u t) = energy μ (decode u) := by
    rw [← hY0 u]
    exact energy_forward (hY u) (hY0 u ▸ decode_interior u) ht
  let S (k : ℕ) := {u : LogSpace n | energy μ (decode u) ≤ k}
  have hrec := hpres.ae_frequently_mem_nhds_of_invariant_cover S
    (fun k ↦ measurableSet_le (log_energy_cont μ).measurable measurable_const)
    (fun k ↦ ((measure_mono (log_sublevel hμ k)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne)
    (fun k ↦ by ext x; change energy μ (Y x 1) ≤ k ↔ _; rw [hE x zero_le_one]; rfl)
    (fun x ↦ exists_nat_ge (energy μ (decode x)))
  let k : Fin n := ⟨0, by omega⟩
  let j : Σ _ : Bool, Fin n := ⟨false, k⟩
  have hnz : ∀ᵐ u ∂ν, u j ≠ 0 := by
    let L : LogSpace n →ₗ[ℝ] ℝ := LinearMap.proj j
    have hp : LinearMap.ker L ≠ ⊤ := by
      intro h
      have h1 : (fun _ ↦ (1 : ℝ)) ∈ LinearMap.ker L := h ▸ trivial
      exact one_ne_zero (show (1 : ℝ) = 0 from h1)
    rw [ae_iff]
    simp only [not_not]
    rw [show {a : LogSpace n | a j = 0} = (LinearMap.ker L : Set (LogSpace n)) from rfl]
    exact addHaar_submodule ν (LinearMap.ker L) hp
  have hit (a : ℕ) (u) : (φ 1)^[a] u = φ a u := by
    induction a with
    | zero => simp [h0]
    | succ a ih => rw [Function.iterate_succ_apply', ih, ← hadd, Nat.cast_succ, add_comm]
  filter_upwards [hrec, hnz] with u hr hu
  have hcluster : MapClusterPt u atTop (fun a : ℕ ↦ φ (a : ℝ) u) := by
    apply mapClusterPt_iff_frequently.mpr
    simpa only [hit] using hr
  obtain ⟨ψ, hconv, hψ⟩ := hcluster.exists_seq_tendsto
  let τ (a : ℕ) : ℝ := ψ a
  have hτ : Tendsto τ atTop atTop := tendsto_natCast_atTop_atTop.comp hψ
  have hreturn : Tendsto (fun a ↦ φ (τ a) u) atTop (𝓝 u) := hconv
  refine ⟨decode_interior u, ⟨Y u, hY u, hY0 u⟩, ?_⟩
  intro y hy hy0
  have heq {s : ℝ} (hs : 0 ≤ s) : y s = Y u s :=
    Domains.Biology.Dynamics.Replicator.eq_of_initial (contDiff_fitness μ) hy (hY u)
      (hy0.trans (hY0 u).symm) hs
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε T
    have hnear := ((decode_cont.continuousAt.tendsto.comp hreturn).eventually
      (Metric.ball_mem_nhds (decode u) hε))
    obtain ⟨a, ha, hTa⟩ := (hnear.and (hτ.eventually (eventually_gt_atTop T))).exists
    have hpos : 0 ≤ τ a := Nat.cast_nonneg _
    exact ⟨τ a, hpos, hTa, by rw [heq hpos]; exact ha⟩
  · let C := energy μ (decode u)
    refine ⟨Real.exp (-(C + C / μ)), Real.exp_pos _, fun s hs ↦ ?_⟩
    rw [heq hs]
    have hpos := decode_interior (φ s u)
    refine ⟨hpos, fun i ↦ ?_⟩
    change Real.exp (-(C + C / μ)) ≤ decode (φ s u) i
    rw [← Real.exp_log (hpos.1 i)]
    apply Real.exp_le_exp.mpr
    exact (energy_bounds hμ hpos (hE u hs).le i).1
  · intro q hlim
    have hyinf : Tendsto (Y u) atTop (𝓝 q) := hlim.congr' (eventually_atTop.mpr ⟨0, fun _ ↦ heq⟩)
    have hfixed (s : ℝ) : Y u s = q := by
      have h1 : Tendsto (fun a ↦ decode (φ s (φ (τ a) u))) atTop (𝓝 (Y u s)) :=
        ((decode_cont.comp (hcont s)).continuousAt.tendsto).comp hreturn
      have htime : Tendsto (fun a ↦ s + τ a) atTop atTop := by
        apply tendsto_atTop.mpr
        intro b
        filter_upwards [hτ.eventually (eventually_ge_atTop (b - s))] with a ha
        linarith
      exact tendsto_nhds_unique h1 (by
        simpa only [Function.comp_def, Y, hadd] using hyinf.comp htime)
    have hevery (s : ℝ) : φ s u = u :=
      decode_inj ((hfixed s).trans ((hfixed 0).symm.trans (hY0 u)))
    have hzero : F u = 0 := by
      have h := hd u 0
      rw [show (fun s ↦ φ s u) = fun _ ↦ u from funext hevery, h0] at h
      exact h.unique (hasDerivAt_const 0 u)
    have hpop := congrFun hzero (⟨true, k⟩ : Σ _ : Bool, Fin n)
    change actionPayoff (game n μ) (fromCumulative u) true k.succ -
      actionPayoff (game n μ) (fromCumulative u) true 0 = 0 at hpop
    simp only [payoff_right] at hpop
    have hequal : fromCumulative u false k.succ = fromCumulative u false 0 := by linarith
    exact hu (by rw [show u j = _ from (log_ratio u false k).symm, hequal, sub_self])

end WantedExt.Biology.CoevolvingRockPaperScissorsWanted
