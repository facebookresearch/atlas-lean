/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProductBondPercolation
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import MathlibExt.Probability.BerryEsseen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Lower bound for the critical probability of range-`R` SIR epidemics

For `R ≥ 0`, `rangeGraph d R` on `ℤ^d` joins distinct vertices whose coordinate differences
have absolute value at most `R`; its degree is `V(R) = (2R+1)^d - 1`. The module defines
the correction `criticalCorrection d R = p_c(R) V(R) - 1` to the mean-field value of the critical
bond-percolation probability, the return probabilities `returnProbability` of a sum of random
vectors to the cube `[-1,1]^d`, the terms `collisionTerm` of the series weighting them, and the
constant `collisionConstant`, and proves in dimensions four to six that `p_c(R) V(R) - 1` is
asymptotically at least `collisionConstant` times `log R / R⁴` (`d = 4`) or `1 / R^d` (`d = 5, 6`).

## Main results

* `WantedExt.Biology.RangeRSIRCriticalProbabilityWanted.critical_probability_lower_bound`: for
  independent increments uniform on `[-1,1]^d` with `4 ≤ d ≤ 6`, the series of collision terms is
  summable when `d ≠ 4`, the lower bound holds with every constant below `collisionConstant` for
  all large `R`, and the rescaled liminf is at least `collisionConstant`.

## Proof outline

The proof does not use a branching random walk. If the mean number of vertices at graph distance
exactly `m` from any vertex of the open subgraph is at most `ρ < 1` for one `m ≥ 1`, then
almost surely no infinite cluster exists. A vertex at distance `m` is the end of an open walk
with `m` steps that no
shorter open path shortcuts. Expanding over the possible shortcuts, which are unique unless the
open subgraph contains a further excursion, bounds this mean by `(pV)^m` minus the weighted return
probabilities of the uniform lattice walk, up to a second-order error. The Berry–Esseen theorem
bounds the lattice return probabilities from above and, in dimension four, from below; in dimensions
five and six they are compared with those of the continuous walk by rounding. Taking `m` fixed
(`d = 5, 6`) or of order `R^(4-t)` with small `t > 0` (`d = 4`) gives the constant.

Source: proof derived here for the range-`R` critical-probability lower bound stated in
`WantedExt.Biology.RangeRSIRCriticalProbabilityWanted` (Jieliang Hong, "A lower bound for pc in
range-R bond percolation in four, five and six dimensions", Stochastic Processes and their
Applications 185 (2025), 104637 (not read; unverified);
preprint arXiv:2307.01466, Theorem 1.1 (not read; unverified)).
-/

@[expose] public section

namespace WantedExt.Biology.RangeRSIRCriticalProbabilityWanted

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

/-- The range-`R` graph on `ℤ^d`: distinct vertices are adjacent when every coordinate
of their difference has absolute value at most `R`. -/
def rangeGraph (d : ℕ) (R : ℤ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := x ≠ y ∧ ∀ i, |x i - y i| ≤ R
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, fun i => by simpa only [abs_sub_comm] using h.2 i⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

/-- `p_c(R)V(R) - 1`, with `V(R) = (2R+1)^d - 1` for nonnegative integer ranges, where
`p_c(R)` is the critical probability for an infinite open cluster in independent Bernoulli
bond percolation on the range-`R` graph. Background, not proved here: on this countable
translation-invariant lattice `p_c(R)` is also the critical point for an infinite cluster at
the origin, hence (Hong, Section 2.1) the survival threshold of the discrete-time SIR epidemic
with one initial infective, in which each infective tries each susceptible neighbour once,
independently with probability `p`, then is removed. -/
noncomputable def criticalCorrection (d : ℕ) (R : ℤ) : ℝ :=
  MathlibExt.Probability.ProductBondPercolation.criticalProb (rangeGraph d R) *
    ((2 * (R : ℝ) + 1) ^ d - 1) - 1

/-- The probability that `Y₀ + ⋯ + Y_{k-1}`, the sum of the first `k` of the random vectors
`Y₀, Y₁, …` in `ℝ^d`, lies in `[-1,1]^d`. No law or independence of the `Yⱼ` is assumed. -/
noncomputable def returnProbability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → (Fin d → ℝ)) (k : ℕ) : ℝ :=
  P.real {ω | (∑ j ∈ Finset.range k, Y j ω) ∈ Set.Icc (-1) 1}

/-- Term `k+1` of the series defining Hong's constant: `⌊(k+3)/2⌋` times the probability that
the sum of the first `k+1` increments lies in `[-1,1]^d`, for any random increments in any
dimension `d`. Hong's series (1.5) has `U_k = Y_1 + ⋯ + Y_k` with `Y_i` i.i.d. uniform on
`[-1,1]^d`, for `d ≥ 5`. -/
noncomputable def collisionTerm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → (Fin d → ℝ)) (k : ℕ) : ℝ :=
  (((k + 3) / 2 : ℕ) : ℝ) * returnProbability P Y (k + 1)

/-- `9/(2π²)` in dimension four; in any other dimension `d`, `2⁻ᵈ` times the sum of the series
terms above, starting with one step, for any random increments. Hong defines `b_d` by (1.5)
for `d ≥ 5`, with i.i.d. increments uniform on `[-1,1]^d`, and sets `b₄ = 9/(2π²)`. For such
increments the series converges in dimensions five and six; this is not proved here, and is
the first conclusion of the wanted lower bound. -/
noncomputable def collisionConstant {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (P : Measure Ω) (Y : ℕ → Ω → (Fin d → ℝ)) : ℝ :=
  if d = 4 then 9 / (2 * Real.pi ^ 2)
  else ((2 : ℝ) ^ d)⁻¹ * ∑' k : ℕ, collisionTerm P Y k

end WantedExt.Biology.RangeRSIRCriticalProbabilityWanted

end

namespace Domains.Biology.Epidemiology.RangeRSIRCriticalProbability

open MeasureTheory ProbabilityTheory

section Walk
variable {A : Type*} [AddCommGroup A] [DecidableEq A]

/-- number of `k`-step walks with steps in `T` from `x` to `0` -/
private def nWalk (T : Finset A) : ℕ → A → ℝ
  | 0, x => if x = 0 then 1 else 0
  | k + 1, x => ∑ s ∈ T, nWalk T k (x + s)

private theorem nWalk_nonneg (T : Finset A) (k : ℕ) (x : A) : 0 ≤ nWalk T k x := by
  induction k generalizing x with
  | zero => simp only [nWalk]; split_ifs <;> norm_num
  | succ k ih => exact Finset.sum_nonneg fun s _ => ih _

omit [DecidableEq A] in
private theorem sum_symm {T : Finset A} (hT : ∀ s ∈ T, -s ∈ T) (f : A → ℝ) :
    ∑ s ∈ T, f (-s) = ∑ s ∈ T, f s :=
  Finset.sum_nbij' (fun s => -s) (fun s => -s) hT hT (by simp) (by simp) (by simp)

private theorem nWalk_neg {T : Finset A} (hT : ∀ s ∈ T, -s ∈ T) (k : ℕ) (x : A) :
    nWalk T k (-x) = nWalk T k x := by
  induction k generalizing x with
  | zero => simp [nWalk]
  | succ k ih =>
    simp only [nWalk]
    rw [← sum_symm hT]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih, neg_add, neg_neg, neg_neg]

/-- partial sums of a step sequence over a set of indices -/
private def stepSum {ι : Type*} {T : Finset A} (ξ : ι → T) (D : Finset ι) : A := ∑ e ∈ D, (ξ e : A)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [AddCommGroup A] [DecidableEq A] in
private theorem sum_update (T : Finset A) (e : ι) (F : (ι → T) → ℝ) :
    ∑ ξ : ι → T, ∑ s : T, F (Function.update ξ e s) = T.card * ∑ ξ : ι → T, F ξ := by
  rw [← Fintype.sum_prod_type']
  have h : ∑ x : (ι → T) × T, F (Function.update x.1 e x.2) = ∑ x : (ι → T) × T, F x.1 := by
    refine Finset.sum_nbij' (fun x => (Function.update x.1 e x.2, x.1 e))
      (fun x => (Function.update x.1 e x.2, x.1 e)) (by simp) (by simp) ?_ ?_ (by simp)
    · intro x _; simp
    · intro x _; simp
  rw [h, Fintype.sum_prod_type]
  simp [Finset.mul_sum]

omit [DecidableEq A] [Fintype ι] in
private theorem stepSum_update_of_notMem {T : Finset A} (ξ : ι → T) {D : Finset ι} {e : ι} (s : T)
    (he : e ∉ D) : stepSum (Function.update ξ e s) D = stepSum ξ D := by
  unfold stepSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne]
  rintro rfl; exact he hi

omit [DecidableEq A] [Fintype ι] in
private theorem stepSum_union {T : Finset A} (ξ : ι → T) {D E : Finset ι} (h : Disjoint D E) :
    stepSum ξ (D ∪ E) = stepSum ξ D + stepSum ξ E := Finset.sum_union h

/-- Averaging over a block of steps on which the weight does not depend. -/
private theorem block_sum (T : Finset A) (B : Finset ι) (l : ℕ)
    (f : (ι → T) → ℝ) (Z : (ι → T) → A)
    (hf : ∀ ξ, ∀ e ∈ B, ∀ s, f (Function.update ξ e s) = f ξ)
    (hZ : ∀ ξ, ∀ e ∈ B, ∀ s, Z (Function.update ξ e s) = Z ξ) :
    (T.card : ℝ) ^ B.card * ∑ ξ : ι → T, f ξ * nWalk T l (Z ξ + stepSum ξ B) =
      ∑ ξ : ι → T, f ξ * nWalk T (l + B.card) (Z ξ) := by
  induction B using Finset.induction_on generalizing l with
  | empty => simp [stepSum]
  | insert e B he ih =>
    have key : (T.card : ℝ) * ∑ ξ : ι → T, f ξ * nWalk T l (Z ξ + stepSum ξ (insert e B)) =
        ∑ ξ : ι → T, f ξ * nWalk T (l + 1) (Z ξ + stepSum ξ B) := by
      rw [← sum_update T e]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [nWalk, Finset.mul_sum]
      rw [← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hf ξ e (by simp), hZ ξ e (by simp)]
      congr 2
      rw [Finset.insert_eq, stepSum_union _ (by simpa using he),
        stepSum_update_of_notMem _ _ he]
      simp only [stepSum, Finset.sum_singleton, Function.update_self]
      abel
    rw [Finset.card_insert_of_notMem he, pow_succ, mul_assoc, key,
      ih (l + 1) (fun ξ e' h => hf ξ e' (by simp [h])) (fun ξ e' h => hZ ξ e' (by simp [h]))]
    congr! 3
    omega

private theorem sum_inv_sq (κ n : ℕ) (hκ : 1 ≤ κ) :
    ∑ l ∈ Finset.range n, 1 / ((l + κ : ℕ) : ℝ) ^ 2 ≤ 2 / (κ : ℝ) := by
  have h : ∑ l ∈ Finset.range n, 1 / ((l + κ : ℕ) : ℝ) ^ 2 ≤
      2 / (κ : ℝ) - 2 / ((n + κ : ℕ) : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hk : (1 : ℝ) ≤ ((n + κ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + κ)
      have h2 : ((n + 1 + κ : ℕ) : ℝ) = ((n + κ : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h2]
      set y : ℝ := ((n + κ : ℕ) : ℝ)
      have h3 : 1 / y ^ 2 ≤ 2 / y - 2 / (y + 1) := by
        have : 2 / y - 2 / (y + 1) - 1 / y ^ 2 = (y - 1) / (y ^ 2 * (y + 1)) := by
          field_simp; ring
        have h4 : 0 ≤ (y - 1) / (y ^ 2 * (y + 1)) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      linarith
  have : (0 : ℝ) ≤ 2 / ((n + κ : ℕ) : ℝ) := by positivity
  linarith

section Bounds
variable {T : Finset A} {Q : ℝ} {K : ℕ}

/-- total weight of the loop closure -/
private theorem closure_sum (hV : 0 < T.card)
    (hq : ∀ k, 1 ≤ k → k ≤ K → ∀ x, nWalk T k x ≤ (T.card : ℝ) ^ k * (Q / (k : ℝ) ^ 2))
    (D : Finset ι) (l : ℕ) (h1 : 1 ≤ l + D.card) (hK : l + D.card ≤ K) :
    ∑ ξ : ι → T, nWalk T l (stepSum ξ D) ≤
      (T.card : ℝ) ^ Fintype.card ι * (T.card : ℝ) ^ l * (Q / ((l + D.card : ℕ) : ℝ) ^ 2) := by
  have hV' : (0 : ℝ) < T.card := by exact_mod_cast hV
  have h := block_sum T D l (fun _ => 1) (fun _ => 0) (by simp) (by simp)
  simp only [one_mul, zero_add] at h
  have h2 : ∑ _ξ : ι → T, nWalk T (l + D.card) (0 : A) ≤
      (T.card : ℝ) ^ Fintype.card ι * ((T.card : ℝ) ^ (l + D.card) *
        (Q / ((l + D.card : ℕ) : ℝ) ^ 2)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (hq _ h1 hK 0) (by positivity)
  rw [← h] at h2
  refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) (pow_pos hV' D.card)
  rw [pow_add]; ring

private theorem tail_sum (hV : 0 < T.card) (hQ : 0 ≤ Q)
    (hq : ∀ k, 1 ≤ k → k ≤ K → ∀ x, nWalk T k x ≤ (T.card : ℝ) ^ k * (Q / (k : ℝ) ^ 2))
    (D L B : Finset ι) (l : ℕ) (hB : B ⊆ D) (hBL : Disjoint B L) (hB1 : 1 ≤ B.card)
    (hL1 : 1 ≤ L.card) (hLK : L.card ≤ K) (hBK : l + B.card ≤ K) :
    ∑ ξ : ι → T, nWalk T 0 (stepSum ξ L) * nWalk T l (stepSum ξ D) ≤
      (T.card : ℝ) ^ Fintype.card ι * (T.card : ℝ) ^ l *
        (Q / (L.card : ℝ) ^ 2 * (Q / ((l + B.card : ℕ) : ℝ) ^ 2)) := by
  have hV' : (0 : ℝ) < T.card := by exact_mod_cast hV
  have h := block_sum T B l (fun ξ => nWalk T 0 (stepSum ξ L)) (fun ξ => stepSum ξ (D \ B))
    (fun ξ e he s => by
      simp only [stepSum_update_of_notMem _ _ (Finset.disjoint_left.mp hBL he)])
    (fun ξ e he s => by
      simp only [stepSum_update_of_notMem _ _ (fun h => (Finset.mem_sdiff.mp h).2 he)])
  have hD : ∀ ξ : ι → T, stepSum ξ (D \ B) + stepSum ξ B = stepSum ξ D := fun ξ => by
    rw [← stepSum_union _ Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hB]
  simp only [hD] at h
  have h2 : ∑ ξ : ι → T, nWalk T 0 (stepSum ξ L) * nWalk T (l + B.card) (stepSum ξ (D \ B)) ≤
      ((T.card : ℝ) ^ (l + B.card) * (Q / ((l + B.card : ℕ) : ℝ) ^ 2)) *
        ∑ ξ : ι → T, nWalk T 0 (stepSum ξ L) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hq _ (by omega) hBK _) (nWalk_nonneg _ _ _)
  have h3 := closure_sum (ι := ι) hV hq L 0 (by omega) (by omega)
  simp only [zero_add, pow_zero, mul_one] at h3
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [← h] at h4
  refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) (pow_pos hV' B.card)
  rw [pow_add]; ring

private theorem loop_sum (hV : 0 < T.card) (hQ : 0 ≤ Q)
    (hq : ∀ k, 1 ≤ k → k ≤ K → ∀ x, nWalk T k x ≤ (T.card : ℝ) ^ k * (Q / (k : ℝ) ^ 2))
    (D E : Finset ι) (l : ℕ) (hDE : Disjoint D E) (hD1 : 1 ≤ D.card) (hE1 : 1 ≤ E.card)
    (hEK : E.card ≤ K) (hBK : l + D.card ≤ K) :
    ∑ ξ : ι → T, nWalk T 0 (stepSum ξ (D ∪ E)) * nWalk T l (stepSum ξ D) ≤
      (T.card : ℝ) ^ Fintype.card ι * (T.card : ℝ) ^ l *
        (Q / (E.card : ℝ) ^ 2 * (Q / ((l + D.card : ℕ) : ℝ) ^ 2)) := by
  have hV' : (0 : ℝ) < T.card := by exact_mod_cast hV
  have h := block_sum T E 0 (fun ξ => nWalk T l (stepSum ξ D)) (fun ξ => stepSum ξ D)
    (fun ξ e he s => by
      simp only [stepSum_update_of_notMem _ _ (Finset.disjoint_right.mp hDE he)])
    (fun ξ e he s => by
      simp only [stepSum_update_of_notMem _ _ (Finset.disjoint_right.mp hDE he)])
  simp only [← stepSum_union _ hDE, zero_add] at h
  have h2 : ∑ ξ : ι → T, nWalk T l (stepSum ξ D) * nWalk T E.card (stepSum ξ D) ≤
      ((T.card : ℝ) ^ E.card * (Q / (E.card : ℝ) ^ 2)) *
        ∑ ξ : ι → T, nWalk T l (stepSum ξ D) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hq _ (by omega) hEK _) (nWalk_nonneg _ _ _)
  have h3 := closure_sum (ι := ι) hV hq D l (by omega) hBK
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [← h] at h4
  simp_rw [mul_comm (nWalk T 0 _)]
  refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) (pow_pos hV' E.card)
  ring

end Bounds

section Pairs
variable {T : Finset A} {Q : ℝ} {K m : ℕ} {p Λ : ℝ}

/-- Weighted tail bound, summed over the length of the extra connection. -/
private theorem tail_weight (hV : 0 < T.card) (hQ : 0 ≤ Q) (hp : 0 ≤ p)
    (hΛ : ∀ k ≤ K, (p * T.card) ^ k ≤ Λ)
    (hq : ∀ k, 1 ≤ k → k ≤ K → ∀ x, nWalk T k x ≤ (T.card : ℝ) ^ k * (Q / (k : ℝ) ^ 2))
    (D L B : Finset ι) (hB : B ⊆ D) (hBL : Disjoint B L) (hB1 : 1 ≤ B.card)
    (hL1 : 1 ≤ L.card) (hK : Fintype.card ι + m ≤ K) :
    ∑ ξ : ι → T, p ^ Fintype.card ι * nWalk T 0 (stepSum ξ L) *
        (∑ l ∈ Finset.range (m + 1), p ^ l * nWalk T l (stepSum ξ D)) ≤
      Λ * (8 * Q ^ 2 / (L.card : ℝ) ^ 2) * (1 / (B.card : ℝ)) := by
  have hLι : L.card ≤ Fintype.card ι := Finset.card_le_univ L
  have hBι : B.card ≤ Fintype.card ι := Finset.card_le_univ B
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) (hΛ 0 (Nat.zero_le _))
  have hB' : (0 : ℝ) < B.card := by exact_mod_cast hB1
  calc ∑ ξ : ι → T, p ^ Fintype.card ι * nWalk T 0 (stepSum ξ L) *
        (∑ l ∈ Finset.range (m + 1), p ^ l * nWalk T l (stepSum ξ D))
      = ∑ l ∈ Finset.range (m + 1), p ^ (Fintype.card ι + l) *
          ∑ ξ : ι → T, nWalk T 0 (stepSum ξ L) * nWalk T l (stepSum ξ D) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ξ _ => ?_
        rw [pow_add]; ring
    _ ≤ ∑ l ∈ Finset.range (m + 1), Λ * (Q / (L.card : ℝ) ^ 2) *
          (Q * (1 / ((l + B.card : ℕ) : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : l ≤ m := by simpa [Nat.lt_succ_iff] using hl
        have h := tail_sum hV hQ hq D L B l hB hBL hB1 hL1 (by omega) (by omega)
        refine (mul_le_mul_of_nonneg_left h (pow_nonneg hp _)).trans ?_
        have h2 := hΛ (Fintype.card ι + l) (by omega)
        have h3 : 0 ≤ Q / (L.card : ℝ) ^ 2 * (Q / ((l + B.card : ℕ) : ℝ) ^ 2) := by positivity
        calc _ = (p * T.card) ^ (Fintype.card ι + l) *
              (Q / (L.card : ℝ) ^ 2 * (Q / ((l + B.card : ℕ) : ℝ) ^ 2)) := by
                rw [mul_pow, pow_add (T.card : ℝ)]; ring
          _ ≤ Λ * (Q / (L.card : ℝ) ^ 2 * (Q / ((l + B.card : ℕ) : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right h2 h3
          _ = _ := by ring
    _ = Λ * (Q ^ 2 / (L.card : ℝ) ^ 2) *
          ∑ l ∈ Finset.range (m + 1), 1 / ((l + B.card : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ Λ * (Q ^ 2 / (L.card : ℝ) ^ 2) * (2 / (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq _ _ hB1) (by positivity)
    _ ≤ Λ * (Q ^ 2 / (L.card : ℝ) ^ 2) * (8 / (B.card : ℝ)) := by
        gcongr; norm_num
    _ = _ := by ring

private theorem loop_half (hV : 0 < T.card) (hQ : 0 ≤ Q) (hp : 0 ≤ p)
    (hΛ : ∀ k ≤ K, (p * T.card) ^ k ≤ Λ)
    (hq : ∀ k, 1 ≤ k → k ≤ K → ∀ x, nWalk T k x ≤ (T.card : ℝ) ^ k * (Q / (k : ℝ) ^ 2))
    (D E : Finset ι) (hDE : Disjoint D E) (hD1 : 1 ≤ D.card) (hE1 : 1 ≤ E.card)
    (hle : D.card ≤ E.card) (hK : Fintype.card ι + m ≤ K) :
    ∑ ξ : ι → T, p ^ Fintype.card ι * nWalk T 0 (stepSum ξ (D ∪ E)) *
        (∑ l ∈ Finset.range (m + 1), p ^ l * nWalk T l (stepSum ξ D)) ≤
      Λ * (8 * Q ^ 2 / ((D ∪ E).card : ℝ) ^ 2) * (1 / (D.card : ℝ)) := by
  have hDι : D.card ≤ Fintype.card ι := Finset.card_le_univ D
  have hEι : E.card ≤ Fintype.card ι := Finset.card_le_univ E
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) (hΛ 0 (Nat.zero_le _))
  have hD' : (0 : ℝ) < D.card := by exact_mod_cast hD1
  have hE' : (0 : ℝ) < E.card := by exact_mod_cast hE1
  have hcard : ((D ∪ E).card : ℝ) = D.card + E.card := by
    rw [Finset.card_union_of_disjoint hDE]; push_cast; ring
  have hle' : (D.card : ℝ) ≤ E.card := by exact_mod_cast hle
  calc ∑ ξ : ι → T, p ^ Fintype.card ι * nWalk T 0 (stepSum ξ (D ∪ E)) *
        (∑ l ∈ Finset.range (m + 1), p ^ l * nWalk T l (stepSum ξ D))
      = ∑ l ∈ Finset.range (m + 1), p ^ (Fintype.card ι + l) *
          ∑ ξ : ι → T, nWalk T 0 (stepSum ξ (D ∪ E)) * nWalk T l (stepSum ξ D) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ξ _ => ?_
        rw [pow_add]; ring
    _ ≤ ∑ l ∈ Finset.range (m + 1), Λ * (Q / (E.card : ℝ) ^ 2) *
          (Q * (1 / ((l + D.card : ℕ) : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : l ≤ m := by simpa [Nat.lt_succ_iff] using hl
        have h := loop_sum hV hQ hq D E l hDE hD1 hE1 (by omega) (by omega)
        refine (mul_le_mul_of_nonneg_left h (pow_nonneg hp _)).trans ?_
        have h2 := hΛ (Fintype.card ι + l) (by omega)
        have h3 : 0 ≤ Q / (E.card : ℝ) ^ 2 * (Q / ((l + D.card : ℕ) : ℝ) ^ 2) := by positivity
        calc _ = (p * T.card) ^ (Fintype.card ι + l) *
              (Q / (E.card : ℝ) ^ 2 * (Q / ((l + D.card : ℕ) : ℝ) ^ 2)) := by
                rw [mul_pow, pow_add (T.card : ℝ)]; ring
          _ ≤ Λ * (Q / (E.card : ℝ) ^ 2 * (Q / ((l + D.card : ℕ) : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right h2 h3
          _ = _ := by ring
    _ = Λ * (Q ^ 2 / (E.card : ℝ) ^ 2) *
          ∑ l ∈ Finset.range (m + 1), 1 / ((l + D.card : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ Λ * (Q ^ 2 / (E.card : ℝ) ^ 2) * (2 / (D.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq _ _ hD1) (by positivity)
    _ ≤ Λ * (4 * Q ^ 2 / ((D ∪ E).card : ℝ) ^ 2) * (2 / (D.card : ℝ)) := by
        have : Q ^ 2 / (E.card : ℝ) ^ 2 ≤ 4 * Q ^ 2 / ((D ∪ E).card : ℝ) ^ 2 := by
          rw [hcard, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : ((D.card : ℝ) + E.card) ^ 2 ≤ 4 * (E.card : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg Q)]
        gcongr
    _ = _ := by ring

/-- Weighted loop bound, summed over the length of the extra connection. -/
private theorem loop_weight (hT : ∀ s ∈ T, -s ∈ T) (hV : 0 < T.card) (hQ : 0 ≤ Q) (hp : 0 ≤ p)
    (hΛ : ∀ k ≤ K, (p * T.card) ^ k ≤ Λ)
    (hq : ∀ k, 1 ≤ k → k ≤ K → ∀ x, nWalk T k x ≤ (T.card : ℝ) ^ k * (Q / (k : ℝ) ^ 2))
    (D L : Finset ι) (hDL : D ⊆ L) (hD1 : 1 ≤ D.card) (hlt : D.card < L.card)
    (hK : Fintype.card ι + m ≤ K) :
    ∑ ξ : ι → T, p ^ Fintype.card ι * nWalk T 0 (stepSum ξ L) *
        (∑ l ∈ Finset.range (m + 1), p ^ l * nWalk T l (stepSum ξ D)) ≤
      Λ * (8 * Q ^ 2 / (L.card : ℝ) ^ 2) *
        (1 / (D.card : ℝ) + 1 / ((L.card - D.card : ℕ) : ℝ)) := by
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) (hΛ 0 (Nat.zero_le _))
  have hcE : (L \ D).card = L.card - D.card := Finset.card_sdiff_of_subset hDL
  have hU : D ∪ L \ D = L := Finset.union_sdiff_of_subset hDL
  have hU' : L \ D ∪ D = L := Finset.sdiff_union_of_subset hDL
  rcases le_total D.card (L \ D).card with h | h
  · have h1 := loop_half (m := m) hV hQ hp hΛ hq D (L \ D) Finset.disjoint_sdiff hD1
      (by omega) h hK
    rw [hU] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : (0 : ℝ) ≤ 1 / ((L.card - D.card : ℕ) : ℝ) := by positivity
    linarith
  · have h1 := loop_half (m := m) hV hQ hp hΛ hq (L \ D) D Finset.sdiff_disjoint
      (by omega) hD1 h hK
    rw [hU'] at h1
    refine (le_of_eq ?_).trans (h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · refine Finset.sum_congr rfl fun ξ _ => ?_
      by_cases hz : stepSum ξ L = 0
      · have h2 : stepSum ξ D = -stepSum ξ (L \ D) := by
          rw [eq_neg_iff_add_eq_zero, ← stepSum_union _ Finset.disjoint_sdiff, hU, hz]
        simp only [h2, nWalk_neg hT]
      · simp [nWalk, hz]
    · rw [hcE]
      have : (0 : ℝ) ≤ 1 / (D.card : ℝ) := by positivity
      linarith

end Pairs

end Walk

section Perc
variable {A : Type*}

/-- vertices joined to `v` by at most `k` open edges of `G` -/
private def ball (G : SimpleGraph A) (η : Sym2 A → Bool) (v : A) : ℕ → Set A
  | 0 => {v}
  | k + 1 => ball G η v k ∪ {x | ∃ y ∈ ball G η v k, G.Adj y x ∧ η s(y, x) = true}

variable {G : SimpleGraph A} {η : Sym2 A → Bool} {v : A}

private theorem ball_mono {a b : ℕ} (h : a ≤ b) : ball G η v a ⊆ ball G η v b := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private theorem ball_step {k : ℕ} {y x : A} (hy : y ∈ ball G η v k) (h : G.Adj y x)
    (ho : η s(y, x) = true) : x ∈ ball G η v (k + 1) := Or.inr ⟨y, hy, h, ho⟩

private theorem ball_finite (hG : ∀ x, {y | G.Adj x y}.Finite) (k : ℕ) : (ball G η v k).Finite := by
  induction k with
  | zero => exact Set.finite_singleton v
  | succ k ih =>
    refine ih.union ((ih.biUnion fun y _ => hG y).subset ?_)
    rintro x ⟨y, hy, hxy, -⟩
    exact Set.mem_biUnion hy hxy

/-- the open cluster -/
private def clus (G : SimpleGraph A) (η : Sym2 A → Bool) (v : A) : Set A := ⋃ k, ball G η v k

/-- the configuration with every edge touching `F` closed -/
private noncomputable def offF (F : Set A) (η : Sym2 A → Bool) : Sym2 A → Bool :=
  open scoped Classical in fun e => if ∃ x ∈ F, x ∈ e then false else η e

/-- the configuration with every edge not touching `F` closed -/
private noncomputable def onF (F : Set A) (η : Sym2 A → Bool) : Sym2 A → Bool :=
  open scoped Classical in fun e => if ∃ x ∈ F, x ∈ e then η e else false

private theorem mem_clus_self : v ∈ clus G η v := Set.mem_iUnion.mpr ⟨0, rfl⟩

private theorem clus_step {y x : A} (hy : y ∈ clus G η v) (h : G.Adj y x)
    (ho : η s(y, x) = true) : x ∈ clus G η v := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨k + 1, ball_step hk h ho⟩

private theorem ball_onF_aux {F : Set A} {m : ℕ} (hF : ball G η v m ⊆ F) :
    ∀ k ≤ m + 1, ball G (onF F η) v k = ball G η v k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hsub : ball G η v k ⊆ F := (ball_mono (by omega)).trans hF
    simp only [ball, ih (by omega)]
    congr 1
    ext x
    refine exists_congr fun y => and_congr_right fun hy => and_congr_right fun _ => ?_
    have : ∃ z ∈ F, z ∈ s(y, x) := ⟨y, hsub hy, by simp⟩
    simp only [onF, ite_eq_left this]

private theorem ball_onF_iff {F : Set A} {m : ℕ} :
    ball G (onF F η) v m = F ↔ ball G η v m = F := by
  constructor
  · intro h
    have key : ∀ k ≤ m, ball G η v k = ball G (onF F η) v k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hsub : ball G (onF F η) v k ⊆ F := (ball_mono (by omega)).trans h.subset
        simp only [ball, ih (by omega)]
        congr 1
        ext x
        refine exists_congr fun y => and_congr_right fun hy => and_congr_right fun _ => ?_
        have : ∃ z ∈ F, z ∈ s(y, x) := ⟨y, hsub hy, by simp⟩
        simp only [onF, ite_eq_left this]
    rw [key m le_rfl, h]
  · intro h
    rw [ball_onF_aux h.subset m (by omega), h]

private theorem exists_infinite_off (hG : ∀ x, {y | G.Adj x y}.Finite) (m : ℕ)
    (h : (clus G η v).Infinite) :
    ∃ x ∈ ball G η v (m + 1) \ ball G η v m,
      (clus G (offF (ball G η v m) η) x).Infinite := by
  by_contra hcon
  push Not at hcon
  set F := ball G η v m with hFdef
  have hfin : (F ∪ ⋃ x ∈ ball G η v (m + 1) \ F, clus G (offF F η) x).Finite := by
    refine (ball_finite hG m).union (Set.Finite.biUnion ((ball_finite hG (m + 1)).sdiff) ?_)
    intro x hx
    exact hcon x hx
  refine h (hfin.subset ?_)
  refine Set.iUnion_subset fun k => ?_
  induction k with
  | zero =>
    rintro x rfl
    exact Or.inl (ball_mono (Nat.zero_le m) rfl)
  | succ k ih =>
    rintro x (hx | ⟨y, hy, hadj, ho⟩)
    · exact ih hx
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    rcases ih hy with hyF | hyU
    · exact Or.inr (Set.mem_biUnion (⟨ball_step hyF hadj ho, hxF⟩ :
        x ∈ ball G η v (m + 1) \ F) mem_clus_self)
    · by_cases hyF : y ∈ F
      · exact Or.inr (Set.mem_biUnion (⟨ball_step hyF hadj ho, hxF⟩ :
          x ∈ ball G η v (m + 1) \ F) mem_clus_self)
      obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp hyU
      refine Or.inr (Set.mem_biUnion hz (clus_step hyz hadj ?_))
      have : ¬ ∃ t ∈ F, t ∈ s(y, x) := by
        rintro ⟨t, ht, hts⟩
        rcases Sym2.mem_iff.mp hts with rfl | rfl
        · exact hyF ht
        · exact hxF ht
      simp only [offF, ite_eq_right this, ho]

end Perc

section Perc2
variable {A : Type*} [Countable A] {G : SimpleGraph A}

private theorem measurableSet_ball (v x : A) (k : ℕ) :
    MeasurableSet {η : Sym2 A → Bool | x ∈ ball G η v k} := by
  induction k generalizing x with
  | zero => exact MeasurableSet.const _
  | succ k ih =>
    have : {η : Sym2 A → Bool | x ∈ ball G η v (k + 1)} =
        {η | x ∈ ball G η v k} ∪ ⋃ y : A, {η | y ∈ ball G η v k} ∩
          ({η | G.Adj y x} ∩ {η | η s(y, x) = true}) := by
      ext η
      simp [ball]
    rw [this]
    refine (ih x).union (MeasurableSet.iUnion fun y => (ih y).inter
      ((MeasurableSet.const _).inter ?_))
    have hm : Measurable (fun η : Sym2 A → Bool => η s(y, x)) := measurable_pi_apply _
    exact hm (measurableSet_singleton true)

private theorem measurableSet_ball_eq (v : A) (k : ℕ) (F : Set A) :
    MeasurableSet {η : Sym2 A → Bool | ball G η v k = F} := by
  have : {η : Sym2 A → Bool | ball G η v k = F} =
      ⋂ x : A, {η | x ∈ ball G η v k ↔ x ∈ F} := by
    ext η; simp [Set.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hx : x ∈ F
  · simpa only [hx, iff_true] using measurableSet_ball v x k
  · simp only [hx, iff_false]
    exact (measurableSet_ball v x k).compl

private theorem measurableSet_clus_infinite (v : A) :
    MeasurableSet {η : Sym2 A → Bool | (clus G η v).Infinite} := by
  have : {η : Sym2 A → Bool | (clus G η v).Infinite} =
      ⋂ F : Finset A, ⋃ x : A, ⋃ k : ℕ, {η | x ∉ F} ∩ {η | x ∈ ball G η v k} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h F
      obtain ⟨x, hx, hxF⟩ := h.exists_notMem_finset F
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact ⟨x, k, hxF, hk⟩
    · intro h hfin
      obtain ⟨x, k, hx, hk⟩ := h hfin.toFinset
      exact hx (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨k, hk⟩))
  rw [this]
  exact MeasurableSet.iInter fun F => MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter (measurableSet_ball v x k)

omit [Countable A] in
/-- Events read off the edges touching `F` and off the other edges are independent. -/
private theorem indep_on_off (ν : Sym2 A → Measure Bool) [∀ e, IsProbabilityMeasure (ν e)]
    (F : Set A) {E₁ E₂ : Set (Sym2 A → Bool)} (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂) :
    Measure.infinitePi ν ({η | onF F η ∈ E₁} ∩ {η | offF F η ∈ E₂}) =
      Measure.infinitePi ν {η | onF F η ∈ E₁} * Measure.infinitePi ν {η | offF F η ∈ E₂} := by
  classical
  have hi : iIndep (fun e : Sym2 A => MeasurableSpace.comap (fun η : Sym2 A → Bool => η e) ⊤)
      (Measure.infinitePi ν) :=
    iIndepFun_infinitePi (P := ν) (X := fun _ b => b) (fun _ => measurable_id)
  have hS := indep_iSup_of_disjoint (fun e => (measurable_pi_apply e).comap_le) hi
    (S := {e | ∃ x ∈ F, x ∈ e}) (T := {e | ∃ x ∈ F, x ∈ e}ᶜ) disjoint_compl_right
  refine (Indep_iff _ _ _).mp hS _ _ ?_ ?_
  · refine (?_ : @Measurable _ _ (_) MeasurableSpace.pi (onF F)) h₁
    refine (@measurable_pi_iff _ _ _ (_) _ _).mpr fun e => ?_
    by_cases he : ∃ x ∈ F, x ∈ e
    · simp only [onF, ite_eq_left he]
      refine Measurable.mono (comap_measurable (fun η : Sym2 A → Bool => η e)) ?_ le_rfl
      exact le_iSup₂_of_le e he le_rfl
    · simp only [onF, ite_eq_right he]
      exact measurable_const
  · refine (?_ : @Measurable _ _ (_) MeasurableSpace.pi (offF F)) h₂
    refine (@measurable_pi_iff _ _ _ (_) _ _).mpr fun e => ?_
    by_cases he : ∃ x ∈ F, x ∈ e
    · simp only [offF, ite_eq_left he]
      exact measurable_const
    · simp only [offF, ite_eq_right he]
      refine Measurable.mono (comap_measurable (fun η : Sym2 A → Bool => η e)) ?_ le_rfl
      exact le_iSup₂_of_le e he le_rfl

omit [Countable A] in
private theorem clus_offF_subset (F : Set A) (η : Sym2 A → Bool) (v : A) :
    clus G (offF F η) v ⊆ clus G η v := by
  refine Set.iUnion_subset fun k => ?_
  induction k with
  | zero => rintro x rfl; exact mem_clus_self
  | succ k ih =>
    rintro x (hx | ⟨y, hy, hadj, ho⟩)
    · exact ih hx
    · refine clus_step (ih hy) hadj ?_
      by_contra hcon
      simp only [offF] at ho
      split_ifs at ho
      exact hcon ho

/-- A mean number of vertices at distance `m + 1` below one rules out infinite clusters a.s. -/
private theorem no_infinite_of_sphere (hG : ∀ x, {y | G.Adj x y}.Finite)
    (ν : Sym2 A → Measure Bool) [∀ e, IsProbabilityMeasure (ν e)] (m : ℕ) {ρ : ENNReal}
    (hρ : ρ < 1)
    (h : ∀ v, ∑' x : A, Measure.infinitePi ν
      {η | x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m} ≤ ρ) :
    Measure.infinitePi ν {η | ∃ v, (clus G η v).Infinite} = 0 := by
  classical
  set μ := Measure.infinitePi ν with hμ
  set S₀ : ENNReal := ⨆ v : A, μ {η | (clus G η v).Infinite} with hS₀
  have hS₀1 : S₀ ≤ 1 := iSup_le fun v => prob_le_one
  have key : ∀ v, μ {η | (clus G η v).Infinite} ≤ ρ * S₀ := by
    intro v
    have hsub : {η : Sym2 A → Bool | (clus G η v).Infinite} ⊆
        ⋃ x : A, ⋃ F : Finset A, {η | onF (F : Set A) η ∈
            {η | ball G η v m = F ∧ x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m}} ∩
          {η | offF (F : Set A) η ∈ {η | (clus G η x).Infinite}} := by
      intro η hη
      obtain ⟨x, hx, hinf⟩ := exists_infinite_off hG m hη
      have hfin := ball_finite (η := η) (v := v) hG m
      simp only [Set.mem_iUnion]
      refine ⟨x, hfin.toFinset, ?_, ?_⟩
      · have h1 : ball G η v m = (hfin.toFinset : Set A) := by simp
        have h2 := ball_onF_aux (F := (hfin.toFinset : Set A)) (m := m) h1.subset
        exact ⟨ball_onF_iff.mpr h1, by rw [h2 _ le_rfl]; exact hx.1,
          by rw [h2 _ (by omega)]; exact hx.2⟩
      · simpa using hinf
    have hEon : ∀ (x : A) (F : Finset A), {η : Sym2 A → Bool | onF (F : Set A) η ∈
        {η | ball G η v m = F ∧ x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m}} =
        {η | ball G η v m = F ∧ x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m} := by
      intro x F
      ext η
      simp only [Set.mem_ofPred_eq, ball_onF_iff]
      refine and_congr_right fun h1 => ?_
      have h2 := ball_onF_aux (F := (F : Set A)) (m := m) h1.subset
      rw [h2 _ le_rfl, h2 _ (by omega)]
    have hmeas : ∀ (x : A) (F : Finset A), MeasurableSet {η : Sym2 A → Bool |
        ball G η v m = F ∧ x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m} := fun x F =>
      (measurableSet_ball_eq v m F).inter
        ((measurableSet_ball v x (m + 1)).inter (measurableSet_ball v x m).compl)
    calc μ {η | (clus G η v).Infinite}
        ≤ ∑' x : A, ∑' F : Finset A, μ ({η | onF (F : Set A) η ∈
            {η | ball G η v m = F ∧ x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m}} ∩
          {η | offF (F : Set A) η ∈ {η | (clus G η x).Infinite}}) :=
          (measure_mono hsub).trans ((measure_iUnion_le _).trans
            (tsum_le_tsum fun x => measure_iUnion_le _))
      _ ≤ ∑' x : A, ∑' F : Finset A, μ {η | ball G η v m = F ∧
            x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m} * S₀ := by
          refine tsum_le_tsum fun x => tsum_le_tsum fun F => ?_
          rw [indep_on_off ν F (hmeas x F) (measurableSet_clus_infinite x), hEon]
          gcongr
          refine (measure_mono fun η hη => ?_).trans
            (le_iSup (fun v : A => μ {η | (clus G η v).Infinite}) x)
          exact Set.Infinite.mono (clus_offF_subset _ _ _) hη
      _ = ∑' x : A, μ {η | x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m} * S₀ := by
          refine tsum_congr fun x => ?_
          rw [ENNReal.tsum_mul_right]
          congr 1
          rw [← measure_iUnion _ (hmeas x)]
          · congr 1
            ext η
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨F, -, h⟩; exact h
            · intro h
              exact ⟨(ball_finite (η := η) (v := v) hG m).toFinset, by simp, h⟩
          · intro F F' hne
            refine Set.disjoint_left.mpr fun η h1 h2 => hne ?_
            exact Finset.coe_injective (h1.1.symm.trans h2.1)
      _ ≤ ρ * S₀ := by
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact h v
  have hS₀0 : S₀ = 0 := by
    by_contra hne
    have h1 : S₀ ≤ ρ * S₀ := iSup_le key
    have h2 : ρ * S₀ < 1 * S₀ :=
      ENNReal.mul_lt_mul_left hne (ne_top_of_le_ne_top ENNReal.one_ne_top hS₀1) hρ
    rw [one_mul] at h2
    exact absurd h1 (not_le.mpr h2)
  have hset : {η : Sym2 A → Bool | ∃ v, (clus G η v).Infinite} =
      ⋃ v, {η | (clus G η v).Infinite} := by ext; simp
  rw [hset, measure_iUnion_null_iff]
  intro v
  exact le_antisymm ((le_iSup (fun v : A => μ {η | (clus G η v).Infinite}) v).trans hS₀0.le)
    (zero_le)

end Perc2

section Comb
variable {A : Type*} [AddCommGroup A] [DecidableEq A] {T : Finset A}

/-- the block of indices `a ≤ e < b` -/
private def blk (n a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun e => a ≤ e.val ∧ e.val < b

/-- the walk from `v` with given steps -/
private def path (v : A) {n : ℕ} (γ : Fin n → T) (t : ℕ) : A := v + stepSum γ (blk n 0 t)

omit [DecidableEq A] in
@[simp] private theorem path_zero (v : A) {n : ℕ} (γ : Fin n → T) : path v γ 0 = v := by
  simp [path, stepSum, blk]

omit [DecidableEq A] in
private theorem path_succ (v : A) {n : ℕ} (γ : Fin n → T) (e : Fin n) :
    path v γ (e.val + 1) = path v γ e.val + γ e := by
  have : blk n 0 (e.val + 1) = insert e (blk n 0 e.val) := by
    ext x; simp [blk, Fin.ext_iff]; omega
  rw [path, path, this, stepSum, Finset.sum_insert (by simp [blk]), stepSum]
  abel

omit [DecidableEq A] in
private theorem path_step (v : A) {n : ℕ} (γ : Fin n → T) {t : ℕ} (ht : t < n) :
    path v γ (t + 1) - path v γ t ∈ T := by
  have := path_succ v γ ⟨t, ht⟩
  simp only at this
  rw [this, add_sub_cancel_left]
  exact (γ _).2

/-- `l` further open edges lead from `a` to `b`, all distinct and outside `H` -/
private def Exc (T : Finset A) (η : Sym2 A → Bool) : ℕ → Finset (Sym2 A) → A → A → Prop
  | 0, _, a, b => a = b
  | l + 1, H, a, b => ∃ s ∈ T, s(a, a + s) ∉ H ∧ η s(a, a + s) = true ∧
      Exc T η l (insert s(a, a + s) H) (a + s) b

private theorem exc_of_path (η : Sym2 A → Bool) (l : ℕ) (H : Finset (Sym2 A)) (σ : ℕ → A)
    (hinj : Set.InjOn σ (Set.Iic l))
    (h : ∀ t < l, σ (t + 1) - σ t ∈ T ∧ η s(σ t, σ (t + 1)) = true ∧
      s(σ t, σ (t + 1)) ∉ H) : Exc T η l H (σ 0) (σ l) := by
  induction l generalizing H σ with
  | zero => rfl
  | succ l ih =>
    have h0 := h 0 (by omega)
    have h1 : σ 0 + (σ (0 + 1) - σ 0) = σ 1 := by simp
    refine ⟨σ (0 + 1) - σ 0, h0.1, ?_, ?_, ?_⟩
    · rw [h1]; exact h0.2.2
    · rw [h1]; exact h0.2.1
    · rw [h1]
      refine ih _ (fun t => σ (t + 1)) ?_ ?_
      · intro a ha b hb hab
        have := hinj (x₁ := a + 1) (x₂ := b + 1) (by simp at ha ⊢; omega)
          (by simp at hb ⊢; omega) hab
        omega
      · intro t ht
        have h2 := h (t + 1) (by omega)
        refine ⟨h2.1, h2.2.1, fun hmem => ?_⟩
        rcases Finset.mem_insert.mp hmem with h3 | h3
        · have h4 : σ 0 ∈ s(σ (t + 1), σ (t + 1 + 1)) := by rw [h3]; simp
          rcases Sym2.mem_iff.mp h4 with h5 | h5
          · have := hinj (x₁ := 0) (x₂ := t + 1) (by simp) (by simp; omega) h5
            omega
          · have := hinj (x₁ := 0) (x₂ := t + 1 + 1) (by simp) (by simp; omega) h5
            omega
        · exact h2.2.2 h3

private theorem measurableSet_exc (l : ℕ) (H : Finset (Sym2 A)) (a b : A) :
    MeasurableSet {η : Sym2 A → Bool | Exc T η l H a b} := by
  induction l generalizing H a with
  | zero => exact MeasurableSet.const _
  | succ l ih =>
    have : {η : Sym2 A → Bool | Exc T η (l + 1) H a b} =
        ⋃ s ∈ T, {η | s(a, a + s) ∉ H} ∩ ({η | η s(a, a + s) = true} ∩
          {η | Exc T η l (insert s(a, a + s) H) (a + s) b}) := by
      ext η; simp only [Exc, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    rw [this]
    refine Finset.measurableSet_biUnion _ fun s _ => (MeasurableSet.const _).inter
      (MeasurableSet.inter ?_ (ih _ _))
    have hm : Measurable (fun η : Sym2 A → Bool => η s(a, a + s)) := measurable_pi_apply _
    exact hm (measurableSet_singleton true)

/-- all edges of `H` are open -/
private def Opn (η : Sym2 A → Bool) (H : Finset (Sym2 A)) : Prop := ∀ e ∈ H, η e = true

omit [AddCommGroup A] [DecidableEq A] in
private theorem measurableSet_opn (H : Finset (Sym2 A)) :
    MeasurableSet {η : Sym2 A → Bool | Opn η H} := by
  have : {η : Sym2 A → Bool | Opn η H} = ⋂ e ∈ H, {η | η e = true} := by ext; simp [Opn]
  rw [this]
  refine Finset.measurableSet_biInter _ fun e _ => ?_
  have hm : Measurable (fun η : Sym2 A → Bool => η e) := measurable_pi_apply _
  exact hm (measurableSet_singleton true)

variable {μ : Measure (Sym2 A → Bool)} [IsProbabilityMeasure μ] {p : ℝ}

private theorem exc_prob (hp : 0 ≤ p) (hμ : ∀ H, μ.real {η | Opn η H} = p ^ H.card)
    (l : ℕ) (H : Finset (Sym2 A)) (a b : A) :
    μ.real {η | Opn η H ∧ Exc T η l H a b} ≤ p ^ (H.card + l) * nWalk T l (a - b) := by
  induction l generalizing H a with
  | zero =>
    by_cases hab : a = b
    · simpa [Exc, hab, nWalk] using (hμ H).le
    · simp [Exc, hab, nWalk, sub_eq_zero]
  | succ l ih =>
    have hsub : {η : Sym2 A → Bool | Opn η H ∧ Exc T η (l + 1) H a b} ⊆
        ⋃ s ∈ T, {η | s(a, a + s) ∉ H ∧ Opn η (insert s(a, a + s) H) ∧
          Exc T η l (insert s(a, a + s) H) (a + s) b} := by
      rintro η ⟨h1, s, hs, h2, h3, h4⟩
      simp only [Set.mem_iUnion]
      refine ⟨s, hs, h2, fun e he => ?_, h4⟩
      rcases Finset.mem_insert.mp he with rfl | he
      · exact h3
      · exact h1 e he
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    rw [nWalk, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : s(a, a + s) ∈ H
    · simp only [hs, not_true_eq_false, false_and, Set.ofPred_false, measureReal_empty]
      exact mul_nonneg (pow_nonneg hp _) (nWalk_nonneg _ _ _)
    · have hmono : {η : Sym2 A → Bool | s(a, a + s) ∉ H ∧ Opn η (insert s(a, a + s) H) ∧
          Exc T η l (insert s(a, a + s) H) (a + s) b} ⊆ {η | Opn η (insert s(a, a + s) H) ∧
          Exc T η l (insert s(a, a + s) H) (a + s) b} := by
        rintro η ⟨-, h⟩; exact h
      refine (measureReal_mono hmono (measure_ne_top _ _)).trans ((ih _ _).trans (le_of_eq ?_))
      rw [Finset.card_insert_of_notMem hs, add_right_comm, add_assoc, sub_add_eq_add_sub]

/-- the edges of a walk -/
private def seg (w : ℕ → A) (n : ℕ) : Finset (Sym2 A) :=
  (Finset.range n).image fun t => s(w t, w (t + 1))

omit [AddCommGroup A] in
private theorem mem_seg {w : ℕ → A} {n : ℕ} {e : Sym2 A} :
    e ∈ seg w n ↔ ∃ t < n, s(w t, w (t + 1)) = e := by simp [seg]

omit [AddCommGroup A] [DecidableEq A] in
private theorem edge_inj {w : ℕ → A} {n : ℕ} (hw : Set.InjOn w (Set.Iic n)) {t u : ℕ} (ht : t < n)
    (hu : u < n) (h : s(w t, w (t + 1)) = s(w u, w (u + 1))) : t = u := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hw (by simp; omega) (by simp; omega) h1
  · have := hw (by simp; omega) (by simp; omega) h1
    have := hw (by simp; omega) (by simp; omega) h2
    omega

omit [AddCommGroup A] in
private theorem card_seg {w : ℕ → A} {n : ℕ} (hw : Set.InjOn w (Set.Iic n)) :
    (seg w n).card = n := by
  rw [seg, Finset.card_image_of_injOn, Finset.card_range]
  intro t ht u hu h
  exact edge_inj hw (by simpa using ht) (by simpa using hu) h

/-- An injective open path between two points of `S` that uses an edge outside `H`
contains an excursion off `H`. -/
private theorem exists_exc (η : Sym2 A → Bool) {z : ℕ → A} {n : ℕ} (hz : Set.InjOn z (Set.Iic n))
    (hstep : ∀ t < n, z (t + 1) - z t ∈ T) (ho : ∀ t < n, η s(z t, z (t + 1)) = true)
    (S : Set A) (H : Finset (Sym2 A)) (hHS : ∀ e ∈ H, ∀ x ∈ e, x ∈ S) (h0 : z 0 ∈ S)
    (hn : z n ∈ S) {t₀ : ℕ} (ht₀ : t₀ < n) (hout : s(z t₀, z (t₀ + 1)) ∉ H) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ l, 1 ≤ l ∧ l ≤ n ∧ Exc T η l H a b := by
  classical
  set s₀ := Nat.findGreatest (fun s => z s ∈ S) t₀ with hs₀
  have hs₀S : z s₀ ∈ S := Nat.findGreatest_spec (P := fun s => z s ∈ S) (Nat.zero_le _) h0
  have hs₀le : s₀ ≤ t₀ := Nat.findGreatest_le _
  have hs₀max : ∀ s, s₀ < s → s ≤ t₀ → z s ∉ S := fun s h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hex : ∃ s, t₀ < s ∧ z s ∈ S := ⟨n, ht₀, hn⟩
  set s₁ := Nat.find hex with hs₁
  have hs₁S := Nat.find_spec hex
  have hs₁min : ∀ s, t₀ < s → s < s₁ → z s ∉ S := fun s h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, h3⟩
  have hs₁n : s₁ ≤ n := Nat.find_min' hex ⟨ht₀, hn⟩
  rw [← hs₁] at hs₁S
  refine ⟨z s₀, hs₀S, z s₁, hs₁S.2, fun h => ?_, s₁ - s₀, by omega, by omega, ?_⟩
  · have := hz (by simp; omega) (by simp; omega) h
    omega
  have h := exc_of_path (T := T) η (s₁ - s₀) H (fun t => z (s₀ + t)) ?_ ?_
  · simpa [Nat.add_sub_cancel' (by omega : s₀ ≤ s₁)] using h
  · intro a ha b hb hab
    simp only [Set.mem_Iic] at ha hb
    have := hz (x₁ := s₀ + a) (x₂ := s₀ + b) (by simp; omega) (by simp; omega) hab
    omega
  · intro t ht
    refine ⟨hstep (s₀ + t) (by omega), ho (s₀ + t) (by omega), fun hmem => ?_⟩
    have h1 := hHS _ hmem (z (s₀ + t)) (by simp)
    have h2 := hHS _ hmem (z (s₀ + t + 1)) (by simp [add_assoc])
    have h3 : t = 0 := by
      by_contra hne
      by_cases h4 : s₀ + t ≤ t₀
      · exact hs₀max _ (by omega) h4 h1
      · exact hs₁min _ (by omega) (by omega) h1
    have h5 : s₀ = t₀ := by
      by_contra hne
      exact hs₀max (s₀ + t + 1) (by omega) (by omega) h2
    subst h3
    rw [← h5] at hout
    exact hout hmem

end Comb

section Comb2
variable {A : Type*} [AddCommGroup A] [DecidableEq A] {T : Finset A}

/-- truncated Green function weight -/
private def gr (T : Finset A) (p : ℝ) (m : ℕ) (x : A) : ℝ :=
  ∑ l ∈ Finset.range (m + 1), p ^ l * nWalk T l x

private theorem gr_nonneg {p : ℝ} (hp : 0 ≤ p) (m : ℕ) (x : A) : 0 ≤ gr T p m x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hp _) (nWalk_nonneg _ _ _)

private theorem one_le_gr_zero {p : ℝ} (hp : 0 ≤ p) (m : ℕ) : 1 ≤ gr T p m (0 : A) := by
  have := Finset.single_le_sum (f := fun l => p ^ l * nWalk T l (0 : A))
    (fun l _ => mul_nonneg (pow_nonneg hp l) (nWalk_nonneg T l 0))
    (Finset.mem_range.mpr (Nat.succ_pos m))
  simp only [nWalk, pow_zero, one_mul, ite_true] at this
  exact this

/-- Sum of truncated ambient walk weights `gr` used to upper-bound extra excursions. -/
private def pen (T : Finset A) (p : ℝ) (m i j ℓ : ℕ) (w z : ℕ → A) : ℝ :=
  (∑ u ∈ Finset.range (m + 1), ∑ u' ∈ Finset.range (m + 1),
      if u < u' ∧ ¬(ℓ = 0 ∧ u = i ∧ u' = j) then gr T p m (w u' - w u) else 0) +
    (∑ u ∈ Finset.range (m + 1), ∑ s ∈ Finset.Ico 1 ℓ, gr T p m (z s - w u)) +
    ∑ s ∈ Finset.Ico 1 ℓ, ∑ s' ∈ Finset.Ico 1 ℓ, if s < s' then gr T p m (z s' - z s) else 0

section
variable {p : ℝ} (hp : 0 ≤ p) (m i j ℓ : ℕ) (w z : ℕ → A)
include hp

private theorem pen_parts : 0 ≤ (∑ u ∈ Finset.range (m + 1), ∑ u' ∈ Finset.range (m + 1),
      if u < u' ∧ ¬(ℓ = 0 ∧ u = i ∧ u' = j) then gr T p m (w u' - w u) else 0) ∧
    0 ≤ (∑ u ∈ Finset.range (m + 1), ∑ s ∈ Finset.Ico 1 ℓ, gr T p m (z s - w u)) ∧
    0 ≤ ∑ s ∈ Finset.Ico 1 ℓ, ∑ s' ∈ Finset.Ico 1 ℓ,
      if s < s' then gr T p m (z s' - z s) else 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  · split_ifs
    · exact gr_nonneg hp _ _
    · exact le_rfl
  · exact gr_nonneg hp _ _
  · split_ifs
    · exact gr_nonneg hp _ _
    · exact le_rfl

private theorem pen_nonneg : 0 ≤ pen T p m i j ℓ w z := by
  obtain ⟨h1, h2, h3⟩ := pen_parts (T := T) hp m i j ℓ w z
  unfold pen; linarith

private theorem one_le_pen_of_ww {u u' : ℕ} (hu : u < u') (hu' : u' ≤ m) (h : w u = w u')
    (hne : ¬(ℓ = 0 ∧ u = i ∧ u' = j)) : 1 ≤ pen T p m i j ℓ w z := by
  obtain ⟨-, h2, h3⟩ := pen_parts (T := T) hp m i j ℓ w z
  have hnn : ∀ a b, 0 ≤ if a < b ∧ ¬(ℓ = 0 ∧ a = i ∧ b = j) then gr T p m (w b - w a) else 0 := by
    intro a b; split_ifs
    · exact gr_nonneg hp _ _
    · exact le_rfl
  have h1 := Finset.single_le_sum (f := fun u => ∑ u' ∈ Finset.range (m + 1),
      if u < u' ∧ ¬(ℓ = 0 ∧ u = i ∧ u' = j) then gr T p m (w u' - w u) else 0)
    (fun a _ => Finset.sum_nonneg fun b _ => hnn a b)
    (Finset.mem_range.mpr (by omega : u < m + 1))
  have h1' := Finset.single_le_sum (f := fun u' =>
      if u < u' ∧ ¬(ℓ = 0 ∧ u = i ∧ u' = j) then gr T p m (w u' - w u) else 0)
    (fun b _ => hnn u b) (Finset.mem_range.mpr (by omega : u' < m + 1))
  have h0 : w u' - w u = 0 := by rw [h, sub_self]
  rw [ite_eq_left ⟨hu, hne⟩, h0] at h1'
  have := one_le_gr_zero (T := T) hp m
  unfold pen; linarith

private theorem one_le_pen_of_wz {u s : ℕ} (hu : u ≤ m) (hs : s ∈ Finset.Ico 1 ℓ) (h : z s = w u) :
    1 ≤ pen T p m i j ℓ w z := by
  obtain ⟨h1, -, h3⟩ := pen_parts (T := T) hp m i j ℓ w z
  have h2 := Finset.single_le_sum (f := fun u => ∑ s ∈ Finset.Ico 1 ℓ, gr T p m (z s - w u))
    (fun a _ => Finset.sum_nonneg fun b _ => gr_nonneg hp _ _)
    (Finset.mem_range.mpr (by omega : u < m + 1))
  have h2' := Finset.single_le_sum (f := fun s => gr T p m (z s - w u))
    (fun b _ => gr_nonneg hp _ _) hs
  rw [h, sub_self] at h2'
  have := one_le_gr_zero (T := T) hp m
  unfold pen; linarith

private theorem one_le_pen_of_zz {s s' : ℕ} (hs : s ∈ Finset.Ico 1 ℓ) (hs' : s' ∈ Finset.Ico 1 ℓ)
    (hlt : s < s') (h : z s = z s') : 1 ≤ pen T p m i j ℓ w z := by
  obtain ⟨h1, h2, -⟩ := pen_parts (T := T) hp m i j ℓ w z
  have hnn : ∀ a b, 0 ≤ if a < b then gr T p m (z b - z a) else 0 := by
    intro a b; split_ifs
    · exact gr_nonneg hp _ _
    · exact le_rfl
  have h3 := Finset.single_le_sum (f := fun s => ∑ s' ∈ Finset.Ico 1 ℓ,
      if s < s' then gr T p m (z s' - z s) else 0)
    (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) hs
  have h3' := Finset.single_le_sum (f := fun s' =>
      if s < s' then gr T p m (z s' - z s) else 0) (fun b _ => hnn s b) hs'
  have h0 : z s' - z s = 0 := by rw [h, sub_self]
  rw [ite_eq_left hlt, h0] at h3'
  have := one_le_gr_zero (T := T) hp m
  unfold pen; linarith
end

/-- the vertex set of the walk with its shortcut -/
private def vtx (m ℓ : ℕ) (w z : ℕ → A) : Set A :=
  {x | (∃ u ≤ m, w u = x) ∨ ∃ s ∈ Finset.Ico 1 ℓ, z s = x}

/-- A shortcut `z` from `w j` to `w i` (`ℓ ≥ 1`) whose interior vertices are pairwise distinct
and disjoint from `w` on `[0, m]`. -/
private structure Good (m i j ℓ : ℕ) (w z : ℕ → A) : Prop where
  h0 : z 0 = w j
  hl : z ℓ = w i
  pos : 1 ≤ ℓ
  wz : ∀ s ∈ Finset.Ico 1 ℓ, ∀ u ≤ m, z s ≠ w u
  zz : ∀ s ∈ Finset.Ico 1 ℓ, ∀ s' ∈ Finset.Ico 1 ℓ, s < s' → z s ≠ z s'

section
variable {m i j ℓ : ℕ} {w z : ℕ → A}

omit [AddCommGroup A] [DecidableEq A] in
private theorem Good.injOn (h : Good m i j ℓ w z) (hw : Set.InjOn w (Set.Iic m)) (hij : i < j)
    (hj : j ≤ m) : Set.InjOn z (Set.Iic ℓ) := by
  have key : ∀ a b, a < b → b ≤ ℓ → z a ≠ z b := by
    intro a b hab hb he
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases hb.lt_or_eq with hb | rfl
      · exact h.wz b (by simp; omega) j hj (by rw [← he, h.h0])
      · rw [h.h0, h.hl] at he
        have := hw (by simp; omega) (by simp; omega) he
        omega
    · rcases hb.lt_or_eq with hb | rfl
      · exact h.zz a (by simp; omega) b (by simp; omega) hab he
      · exact h.wz a (by simp; omega) i (by omega) (by rw [he, h.hl])
  intro a ha b hb he
  simp only [Set.mem_Iic] at ha hb
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd he (key a b h1 hb)
  · exact h1
  · exact absurd he.symm (key b a h1 ha)

omit [AddCommGroup A] [DecidableEq A] in
private theorem Good.mem_vtx (h : Good m i j ℓ w z) (hi : i ≤ m) (hj : j ≤ m) {s : ℕ} (hs : s ≤ ℓ) :
    z s ∈ vtx m ℓ w z := by
  rcases Nat.eq_zero_or_pos s with rfl | h1
  · exact Or.inl ⟨j, hj, h.h0.symm⟩
  · rcases hs.lt_or_eq with h2 | rfl
    · exact Or.inr ⟨s, by simp; omega, rfl⟩
    · exact Or.inl ⟨i, hi, h.hl.symm⟩

omit [AddCommGroup A] in
private theorem Good.edges_vtx (h : Good m i j ℓ w z) (hi : i ≤ m) (hj : j ≤ m) :
    ∀ e ∈ seg w m ∪ seg z ℓ, ∀ x ∈ e, x ∈ vtx m ℓ w z := by
  intro e he x hx
  rcases Finset.mem_union.mp he with he | he <;> obtain ⟨t, ht, rfl⟩ := mem_seg.mp he
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Or.inl ⟨t, by omega, rfl⟩
    · exact Or.inl ⟨t + 1, by omega, rfl⟩
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact h.mem_vtx hi hj (by omega)
    · exact h.mem_vtx hi hj (by omega)

omit [AddCommGroup A] in
private theorem Good.edge_notMem (h : Good m i j ℓ w z) (hw : Set.InjOn w (Set.Iic m))
    (hj : j ≤ m) (hℓ : ℓ < j - i) {t : ℕ} (ht : t < ℓ) :
    s(z t, z (t + 1)) ∉ seg w m := by
  intro hmem
  obtain ⟨u, hu, he⟩ := mem_seg.mp hmem
  have h1 : t = 0 := by
    by_contra hne
    have : z t ∈ s(w u, w (u + 1)) := by rw [he]; simp
    rcases Sym2.mem_iff.mp this with h2 | h2
    · exact h.wz t (by simp; omega) _ (by omega) h2
    · exact h.wz t (by simp; omega) _ (by omega) h2
  have h2 : t + 1 = ℓ := by
    by_contra hne
    have : z (t + 1) ∈ s(w u, w (u + 1)) := by rw [he]; simp
    rcases Sym2.mem_iff.mp this with h2 | h2
    · exact h.wz (t + 1) (by simp; omega) _ (by omega) h2
    · exact h.wz (t + 1) (by simp; omega) _ (by omega) h2
  rw [h2, h1, h.h0, h.hl] at he
  rcases Sym2.eq_iff.mp he with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have := hw (by simp; omega) (by simp; omega) h3
    have := hw (by simp; omega) (by simp; omega) h4
    omega
  · have := hw (by simp; omega) (by simp; omega) h3
    have := hw (by simp; omega) (by simp; omega) h4
    omega

omit [AddCommGroup A] in
private theorem Good.card_edges (h : Good m i j ℓ w z) (hw : Set.InjOn w (Set.Iic m)) (hij : i < j)
    (hj : j ≤ m) (hℓ : ℓ < j - i) : (seg w m ∪ seg z ℓ).card = m + ℓ := by
  rw [Finset.card_union_of_disjoint, card_seg hw, card_seg (h.injOn hw hij hj)]
  refine Finset.disjoint_right.mpr fun e he => ?_
  obtain ⟨t, ht, rfl⟩ := mem_seg.mp he
  exact h.edge_notMem hw hj hℓ ht
end

/-- there is an excursion off the walk and its shortcut -/
private def HasExc (T : Finset A) (η : Sym2 A → Bool) (m ℓ : ℕ) (w z : ℕ → A) : Prop :=
  ∃ a ∈ vtx m ℓ w z, ∃ b ∈ vtx m ℓ w z, a ≠ b ∧
    ∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l (seg w m ∪ seg z ℓ) a b

/-- Without excursions the shortcut is unique. -/
private theorem good_unique (η : Sym2 A → Bool) {m i j ℓ i' j' ℓ' : ℕ} {w z z' : ℕ → A}
    (hw : Set.InjOn w (Set.Iic m))
    (hij : i < j) (hj : j ≤ m) (hij' : i' < j') (hj' : j' ≤ m) (hℓ' : ℓ' < j' - i')
    (h : Good m i j ℓ w z) (h' : Good m i' j' ℓ' w z')
    (hstep : ∀ t < ℓ', z' (t + 1) - z' t ∈ T)
    (ho : Opn η (seg z' ℓ')) (hexc : ¬ HasExc T η m ℓ w z) :
    i' = i ∧ j' = j ∧ ℓ' = ℓ ∧ ∀ t ≤ ℓ, z' t = z t := by
  have hz := h.injOn hw hij hj
  have hz' := h'.injOn hw hij' hj'
  have hpos := h'.pos
  have key : ∀ t < ℓ', ∃ u < ℓ, s(z u, z (u + 1)) = s(z' t, z' (t + 1)) := by
    intro t ht
    rw [← mem_seg]
    by_contra hcon
    refine hexc ?_
    obtain ⟨a, ha, b, hb, hab, l, hl1, hl2, hE⟩ := exists_exc (T := T) η hz' hstep
      (fun t ht => ho _ (mem_seg.mpr ⟨t, ht, rfl⟩)) (vtx m ℓ w z) (seg w m ∪ seg z ℓ)
      (h.edges_vtx (by omega) hj) (Or.inl ⟨j', hj', h'.h0.symm⟩)
      (Or.inl ⟨i', by omega, h'.hl.symm⟩) ht (fun hmem => by
        rcases Finset.mem_union.mp hmem with h1 | h1
        · exact h'.edge_notMem hw hj' hℓ' ht h1
        · exact hcon h1)
    exact ⟨a, ha, b, hb, hab, l, hl1, by omega, hE⟩
  have ends : ∀ k ≤ m, (∃ r ≤ ℓ, z r = w k) → k = i ∨ k = j := by
    rintro k hk ⟨r, hr, he⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [h.h0] at he
      exact Or.inr (hw (by simpa using hk) (by simpa using hj) he.symm)
    · rcases hr.lt_or_eq with hr | rfl
      · exact absurd he (h.wz r (by simp; omega) k hk)
      · rw [h.hl] at he
        exact Or.inl (hw (by simpa using hk) (by simp; omega) he.symm)
  have hj2 : j' = i ∨ j' = j := by
    obtain ⟨u, hu, he⟩ := key 0 (by omega)
    refine ends j' hj' ?_
    have : z' 0 ∈ s(z u, z (u + 1)) := by rw [he]; simp
    rcases Sym2.mem_iff.mp this with h1 | h1
    · exact ⟨u, by omega, by rw [← h1, h'.h0]⟩
    · exact ⟨u + 1, by omega, by rw [← h1, h'.h0]⟩
  have hi2 : i' = i ∨ i' = j := by
    obtain ⟨u, hu, he⟩ := key (ℓ' - 1) (by omega)
    refine ends i' (by omega) ?_
    have : z' (ℓ' - 1 + 1) ∈ s(z u, z (u + 1)) := by rw [he]; simp
    rw [Nat.sub_add_cancel hpos, h'.hl] at this
    rcases Sym2.mem_iff.mp this with h1 | h1
    · exact ⟨u, by omega, h1.symm⟩
    · exact ⟨u + 1, by omega, h1.symm⟩
  obtain ⟨rfl, rfl⟩ : i' = i ∧ j' = j := by omega
  have hind : ∀ t ≤ ℓ', t ≤ ℓ ∧ z' t = z t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      rcases t with - | t
      · exact ⟨by omega, by rw [h.h0, h'.h0]⟩
      obtain ⟨h1, h2⟩ := ih t (by omega) (by omega)
      obtain ⟨u, hu, he⟩ := key t (by omega)
      rcases Sym2.eq_iff.mp he with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have : u = t := hz (by simp; omega) (by simpa using h1) (by rw [h3, h2])
        subst this
        exact ⟨by omega, h4.symm⟩
      · have h5 : u + 1 = t := hz (by simp; omega) (by simpa using h1) (by rw [h4, h2])
        subst h5
        exfalso
        have h7 : z' u = z u := (ih u (by omega) (by omega)).2
        have := hz' (x₁ := u) (x₂ := u + 1 + 1) (by simp; omega) (by simp; omega)
          (by rw [h7, h3])
        omega
  have hℓ : ℓ' = ℓ := by
    obtain ⟨h1, h2⟩ := hind ℓ' le_rfl
    exact hz (by simpa using h1) (by simp) (by rw [← h2, h'.hl, h.hl])
  subst hℓ
  exact ⟨rfl, rfl, rfl, fun t ht => (hind t ht).2⟩

end Comb2

section Geo
variable {A : Type*} [AddCommGroup A] [DecidableEq A] {T : Finset A}

private theorem gr_neg (hT : ∀ s ∈ T, -s ∈ T) (p : ℝ) (m : ℕ) (x : A) :
    gr T p m (-x) = gr T p m x :=
  Finset.sum_congr rfl fun l _ => by rw [nWalk_neg hT]

variable {μ : Measure (Sym2 A → Bool)} [IsProbabilityMeasure μ] {p : ℝ}

private theorem link_prob (hT : ∀ s ∈ T, -s ∈ T) (hp : 0 ≤ p)
    (hμ : ∀ H, μ.real {η | Opn η H} = p ^ H.card) (m : ℕ) (H : Finset (Sym2 A)) (a b : A) :
    μ.real {η | Opn η H ∧ ((∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H a b) ∨
      ∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H b a)} ≤ p ^ H.card * (2 * gr T p m (b - a)) := by
  have key : ∀ c e : A, μ.real {η | Opn η H ∧ ∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H c e} ≤
      p ^ H.card * gr T p m (c - e) := by
    intro c e
    have hsub : {η : Sym2 A → Bool | Opn η H ∧ ∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H c e} ⊆
        ⋃ l ∈ Finset.range (m + 1), {η | Opn η H ∧ Exc T η l H c e} := by
      rintro η ⟨h1, l, -, h3, h4⟩
      simp only [Set.mem_iUnion]
      exact ⟨l, Finset.mem_range.mpr (by omega), h1, h4⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    rw [gr, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => (exc_prob hp hμ l H c e).trans (le_of_eq ?_)
    rw [pow_add]; ring
  have hsub : {η : Sym2 A → Bool | Opn η H ∧ ((∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H a b) ∨
      ∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H b a)} ⊆
      {η | Opn η H ∧ ∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H a b} ∪
        {η | Opn η H ∧ ∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H b a} := by
    rintro η ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have h1 := key a b
  have h2 := key b a
  rw [← neg_sub b a, gr_neg hT] at h1
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith

omit [AddCommGroup A] [DecidableEq A] [IsProbabilityMeasure μ] in
private theorem biUnion_two_le {α β : Type*} (s : Finset α) (t : Finset β)
    (E : α → β → Set (Sym2 A → Bool)) (c : ℝ) (g : α → β → ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ t, μ.real (E a b) ≤ c * g a b) :
    μ.real (⋃ a ∈ s, ⋃ b ∈ t, E a b) ≤ c * ∑ a ∈ s, ∑ b ∈ t, g a b := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => (measureReal_biUnion_finset_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b hb => h a ha b hb

private theorem hasExc_prob (hT : ∀ s ∈ T, -s ∈ T) (hp : 0 ≤ p)
    (hμ : ∀ H, μ.real {η | Opn η H} = p ^ H.card) {m ℓ : ℕ} (i j : ℕ) (w z : ℕ → A)
    (hℓ : 1 ≤ ℓ) (hcard : (seg w m ∪ seg z ℓ).card = m + ℓ) :
    μ.real {η | Opn η (seg w m ∪ seg z ℓ) ∧ HasExc T η m ℓ w z} ≤
      p ^ (m + ℓ) * (2 * pen T p m i j ℓ w z) := by
  set H := seg w m ∪ seg z ℓ with hH
  let E : A → A → Set (Sym2 A → Bool) := fun a b =>
    {η | Opn η H ∧ ((∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H a b) ∨
      ∃ l, 1 ≤ l ∧ l ≤ m ∧ Exc T η l H b a)}
  have hE : ∀ a b, μ.real (E a b) ≤ (2 * p ^ (m + ℓ)) * gr T p m (b - a) := by
    intro a b
    refine (link_prob hT hp hμ m H a b).trans (le_of_eq ?_)
    rw [hcard]; ring
  have hEs : ∀ a b, E a b ⊆ E b a := fun a b η h => ⟨h.1, h.2.symm⟩
  have hsub : {η : Sym2 A → Bool | Opn η H ∧ HasExc T η m ℓ w z} ⊆
      ((⋃ u ∈ Finset.range (m + 1), ⋃ u' ∈ Finset.range (m + 1),
          {η | u < u' ∧ η ∈ E (w u) (w u')}) ∪
        ⋃ u ∈ Finset.range (m + 1), ⋃ s ∈ Finset.Ico 1 ℓ, E (w u) (z s)) ∪
        ⋃ s ∈ Finset.Ico 1 ℓ, ⋃ s' ∈ Finset.Ico 1 ℓ, {η | s < s' ∧ η ∈ E (z s) (z s')} := by
    rintro η ⟨h1, a, ha, b, hb, hab, l, hl⟩
    have hη : η ∈ E a b := ⟨h1, Or.inl ⟨l, hl⟩⟩
    simp only [Set.mem_union, Set.mem_iUnion]
    rcases ha with ⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩ <;> rcases hb with ⟨u', hu', rfl⟩ | ⟨s', hs', rfl⟩
    · refine Or.inl (Or.inl ?_)
      rcases lt_trichotomy u u' with h | h | h
      · exact ⟨u, by simp; omega, u', by simp; omega, h, hη⟩
      · exact absurd (by rw [h]) hab
      · exact ⟨u', by simp; omega, u, by simp; omega, h, hEs _ _ hη⟩
    · exact Or.inl (Or.inr ⟨u, by simp; omega, s', hs', hη⟩)
    · exact Or.inl (Or.inr ⟨u', by simp; omega, s, hs, hEs _ _ hη⟩)
    · refine Or.inr ?_
      rcases lt_trichotomy s s' with h | h | h
      · exact ⟨s, hs, s', hs', h, hη⟩
      · exact absurd (by rw [h]) hab
      · exact ⟨s', hs', s, hs, h, hEs _ _ hη⟩
  have hif : ∀ (q : Prop) [Decidable q] (a b : A), μ.real {η | q ∧ η ∈ E a b} ≤
      (2 * p ^ (m + ℓ)) * if q then gr T p m (b - a) else 0 := by
    intro q _ a b
    by_cases hq : q
    · simp only [hq, true_and, ite_true]; exact hE a b
    · simp [hq]
  have hww : ∀ u u' : ℕ, (u < u' ∧ ¬(ℓ = 0 ∧ u = i ∧ u' = j)) = (u < u') := by
    intro u u'; exact propext ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  have h1 := biUnion_two_le (μ := μ) (Finset.range (m + 1)) (Finset.range (m + 1))
    (fun u u' => {η | u < u' ∧ η ∈ E (w u) (w u')}) _ _ fun u _ u' _ => hif (u < u') _ _
  have h2 := biUnion_two_le (μ := μ) (Finset.range (m + 1)) (Finset.Ico 1 ℓ)
    (fun u s => E (w u) (z s)) _ _ fun u _ s _ => hE _ _
  have h3 := biUnion_two_le (μ := μ) (Finset.Ico 1 ℓ) (Finset.Ico 1 ℓ)
    (fun s s' => {η | s < s' ∧ η ∈ E (z s) (z s')}) _ _ fun s _ s' _ => hif (s < s') _ _
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add_left (measureReal_union_le _ _) _).trans ?_))
  refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
  simp only [pen, hww]
  ring

/-- the walk `w` is open and no open shortcut joins two of its vertices -/
private def Geo (T : Finset A) (η : Sym2 A → Bool) (m : ℕ) (w : ℕ → A) : Prop :=
  Opn η (seg w m) ∧ ∀ i j ℓ, i < j → j ≤ m → ℓ < j - i → ∀ z : ℕ → A, z 0 = w j → z ℓ = w i →
    (∀ t < ℓ, z (t + 1) - z t ∈ T) → ¬ Opn η (seg z ℓ)

private theorem Geo.injOn {η : Sym2 A → Bool} {m : ℕ} {w : ℕ → A} (h : Geo T η m w) :
    Set.InjOn w (Set.Iic m) := by
  have key : ∀ a b, a < b → b ≤ m → w a ≠ w b := fun a b hab hb he =>
    h.2 a b 0 hab hb (by omega) (fun _ => w b) rfl he.symm (by simp) (by simp [Opn, seg])
  intro a ha b hb he
  simp only [Set.mem_Iic] at ha hb
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd he (key a b h1 hb)
  · exact h1
  · exact absurd he.symm (key b a h1 ha)

/-- index set of the possible shortcuts: ends `i < j` and length `ℓ < j - i` -/
private def Tri (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun t => t.1 < t.2.1 ∧ t.2.2 < t.2.1 - t.1

private theorem mem_Tri {m : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ Tri m ↔ t.1 < t.2.1 ∧ t.2.1 ≤ m ∧ t.2.2 < t.2.1 - t.1 := by
  simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- the weight of a shortcut -/
private noncomputable def swt (T : Finset A) (p : ℝ) (m : ℕ) (w : ℕ → A)
    (x : Σ t : ℕ × ℕ × ℕ, Fin t.2.2 → T) : ℝ :=
  if path (w x.1.2.1) x.2 x.1.2.2 = w x.1.1 then
    p ^ x.1.2.2 * (1 - 2 * pen T p m x.1.1 x.1.2.1 x.1.2.2 w (path (w x.1.2.1) x.2)) else 0

private theorem measurableSet_hasExc [Countable A] (m ℓ : ℕ) (w z : ℕ → A) :
    MeasurableSet {η : Sym2 A → Bool | HasExc T η m ℓ w z} := by
  have : {η : Sym2 A → Bool | HasExc T η m ℓ w z} = ⋃ a : A, ⋃ b : A, ⋃ l : ℕ,
      {η | a ∈ vtx m ℓ w z ∧ b ∈ vtx m ℓ w z ∧ a ≠ b ∧ 1 ≤ l ∧ l ≤ m} ∩
        {η | Exc T η l (seg w m ∪ seg z ℓ) a b} := by
    ext η
    simp only [HasExc, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨a, ha, b, hb, hab, l, h1, h2, h3⟩
      exact ⟨a, b, l, ⟨ha, hb, hab, h1, h2⟩, h3⟩
    · rintro ⟨a, b, l, ⟨ha, hb, hab, h1, h2⟩, h3⟩
      exact ⟨a, ha, b, hb, hab, l, h1, h2, h3⟩
  rw [this]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun l =>
    (MeasurableSet.const _).inter (measurableSet_exc _ _ _ _)

private theorem geo_prob_inj [Countable A] (hT : ∀ s ∈ T, -s ∈ T) (hp : 0 ≤ p)
    (hμ : ∀ H, μ.real {η | Opn η H} = p ^ H.card) {m : ℕ} (w : ℕ → A)
    (hw : Set.InjOn w (Set.Iic m)) :
    μ.real {η | Geo T η m w} ≤
      p ^ m * (1 - ∑ x ∈ (Tri m).sigma fun t => (Finset.univ : Finset (Fin t.2.2 → T)),
        swt T p m w x) := by
  classical
  set J := (Tri m).sigma fun t => (Finset.univ : Finset (Fin t.2.2 → T)) with hJ
  have hJm : ∀ x ∈ J, x.1.1 < x.1.2.1 ∧ x.1.2.1 ≤ m ∧ x.1.2.2 < x.1.2.1 - x.1.1 := fun x hx =>
    mem_Tri.mp (Finset.mem_sigma.mp hx).1
  let Z : (Σ t : ℕ × ℕ × ℕ, Fin t.2.2 → T) → ℕ → A := fun x => path (w x.1.2.1) x.2
  let Gd := J.filter fun x => Good m x.1.1 x.1.2.1 x.1.2.2 w (Z x)
  let F : (Σ t : ℕ × ℕ × ℕ, Fin t.2.2 → T) → Set (Sym2 A → Bool) := fun x =>
    {η | Opn η (seg w m ∪ seg (Z x) x.1.2.2)} \
      {η | Opn η (seg w m ∪ seg (Z x) x.1.2.2) ∧ HasExc T η m x.1.2.2 w (Z x)}
  have hFmem : ∀ x η, η ∈ F x → Opn η (seg w m ∪ seg (Z x) x.1.2.2) ∧
      ¬ HasExc T η m x.1.2.2 w (Z x) := fun x η h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩
  have hbadm : ∀ x, MeasurableSet {η : Sym2 A → Bool |
      Opn η (seg w m ∪ seg (Z x) x.1.2.2) ∧ HasExc T η m x.1.2.2 w (Z x)} := fun x =>
    (measurableSet_opn _).inter (measurableSet_hasExc _ _ _ _)
  have hFm : ∀ x, MeasurableSet (F x) := fun x => (measurableSet_opn _).diff (hbadm x)
  have hstep : ∀ (x : Σ t : ℕ × ℕ × ℕ, Fin t.2.2 → T), ∀ t < x.1.2.2,
      Z x (t + 1) - Z x t ∈ T := fun x t ht => path_step _ _ ht
  have hdisj : Set.PairwiseDisjoint (Gd : Set (Σ t : ℕ × ℕ × ℕ, Fin t.2.2 → T)) F := by
    intro x hx y hy hne
    refine Set.disjoint_left.mpr fun η h1 h2 => hne ?_
    obtain ⟨hxJ, hxG⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyJ, hyG⟩ := Finset.mem_filter.mp hy
    obtain ⟨a1, a2, a3⟩ := hJm x hxJ
    obtain ⟨b1, b2, b3⟩ := hJm y hyJ
    have hyo : Opn η (seg (Z y) y.1.2.2) := fun e he =>
      (hFmem y η h2).1 e (Finset.mem_union_right _ he)
    obtain ⟨e1, e2, e3, e4⟩ := good_unique (T := T) η hw a1 a2 b1 b2 b3 hxG hyG
      (hstep y) hyo (hFmem x η h1).2
    obtain ⟨⟨i, j, ℓ⟩, ζ⟩ := x
    obtain ⟨⟨i', j', ℓ'⟩, ζ'⟩ := y
    simp only at e1 e2 e3 e4
    subst e1 e2 e3
    congr 1
    funext e
    have h3 := path_succ (w j') ζ e
    have h4 := path_succ (w j') ζ' e
    have h5 := e4 (e.val + 1) (by have := e.2; simp only at this; omega)
    have h6 := e4 e.val (by have := e.2; simp only at this; omega)
    simp only [Z] at h5 h6
    rw [h3, h4, h6] at h5
    exact Subtype.ext (add_left_cancel h5).symm
  have hFp : ∀ x ∈ Gd, p ^ m * swt T p m w x ≤ μ.real (F x) := by
    intro x hx
    obtain ⟨hxJ, hxG⟩ := Finset.mem_filter.mp hx
    obtain ⟨a1, a2, a3⟩ := hJm x hxJ
    have hcard := hxG.card_edges hw a1 a2 a3
    have h1 := hasExc_prob (μ := μ) hT hp hμ x.1.1 x.1.2.1 w (Z x) hxG.pos hcard
    have hsb : {η : Sym2 A → Bool | Opn η (seg w m ∪ seg (Z x) x.1.2.2) ∧
        HasExc T η m x.1.2.2 w (Z x)} ⊆ {η | Opn η (seg w m ∪ seg (Z x) x.1.2.2)} :=
      fun η h => h.1
    have h2 : μ.real (F x) = p ^ (m + x.1.2.2) - μ.real {η : Sym2 A → Bool |
        Opn η (seg w m ∪ seg (Z x) x.1.2.2) ∧ HasExc T η m x.1.2.2 w (Z x)} :=
      (measureReal_sdiff hsb (hbadm x)).trans (by rw [hμ, hcard])
    have h3 : swt T p m w x = p ^ x.1.2.2 * (1 - 2 * pen T p m x.1.1 x.1.2.1 x.1.2.2 w (Z x)) :=
      ite_eq_left hxG.hl
    rw [h2, h3]
    have : p ^ m * (p ^ x.1.2.2 * (1 - 2 * pen T p m x.1.1 x.1.2.1 x.1.2.2 w (Z x))) =
        p ^ (m + x.1.2.2) - p ^ (m + x.1.2.2) *
          (2 * pen T p m x.1.1 x.1.2.1 x.1.2.2 w (Z x)) := by rw [pow_add]; ring
    rw [this]; linarith
  have hbad : ∀ x ∈ J, x ∉ Gd → swt T p m w x ≤ 0 := by
    intro x hx hxG
    obtain ⟨a1, a2, a3⟩ := hJm x hx
    by_cases hc : path (w x.1.2.1) x.2 x.1.2.2 = w x.1.1
    · have hz0 : Z x 0 = w x.1.2.1 := path_zero _ _
      have hpos : 1 ≤ x.1.2.2 := by
        by_contra hcon
        have h0 : ∀ k, k = 0 → path (w x.1.2.1) x.2 k = w x.1.2.1 := by
          rintro _ rfl; exact path_zero _ _
        rw [h0 _ (by omega)] at hc
        have := hw (by simp; omega) (by simp; omega) hc
        omega
      have hpen : 1 ≤ pen T p m x.1.1 x.1.2.1 x.1.2.2 w (Z x) := by
        by_contra hcon
        refine hxG (Finset.mem_filter.mpr ⟨hx, hz0, hc, hpos, ?_, ?_⟩)
        · intro s hs u hu he
          exact hcon (one_le_pen_of_wz hp _ _ _ _ _ _ hu hs he)
        · intro s hs s' hs' hlt he
          exact hcon (one_le_pen_of_zz hp _ _ _ _ _ _ hs hs' hlt he)
      rw [swt, ite_eq_left hc]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp _) (by linarith)
    · rw [swt, ite_eq_right hc]
  have hsub : {η : Sym2 A → Bool | Geo T η m w} ⊆ {η | Opn η (seg w m)} \ ⋃ x ∈ Gd, F x := by
    rintro η ⟨h1, h2⟩
    refine ⟨h1, fun h3 => ?_⟩
    simp only [Set.mem_iUnion] at h3
    obtain ⟨x, hx, hxF⟩ := h3
    obtain ⟨hxJ, hxG⟩ := Finset.mem_filter.mp hx
    obtain ⟨a1, a2, a3⟩ := hJm x hxJ
    exact h2 x.1.1 x.1.2.1 x.1.2.2 a1 a2 a3 (Z x) hxG.h0 hxG.hl (hstep x) fun e he =>
      (hFmem x η hxF).1 e (Finset.mem_union_right _ he)
  have hUsub : (⋃ x ∈ Gd, F x) ⊆ {η : Sym2 A → Bool | Opn η (seg w m)} := by
    intro η h
    simp only [Set.mem_iUnion] at h
    obtain ⟨x, -, hxF⟩ := h
    exact fun e he => (hFmem x η hxF).1 e (Finset.mem_union_left _ he)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  rw [measureReal_sdiff hUsub (Finset.measurableSet_biUnion _ fun x _ => hFm x), hμ, card_seg hw,
    measureReal_biUnion_finset hdisj fun x _ => hFm x]
  have h1 : p ^ m * ∑ x ∈ J, swt T p m w x ≤ ∑ x ∈ Gd, μ.real (F x) := by
    have h2 : ∑ x ∈ J, swt T p m w x ≤ ∑ x ∈ Gd, swt T p m w x := by
      rw [← Finset.sum_filter_add_sum_filter_not J (fun x => x ∈ Gd)]
      have h3 : J.filter (fun x => x ∈ Gd) = Gd := by
        ext x; simp only [Gd, Finset.mem_filter]; tauto
      rw [h3]
      have h4 : ∑ x ∈ J.filter (fun x => x ∉ Gd), swt T p m w x ≤ 0 :=
        Finset.sum_nonpos fun x hx => hbad x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hp m)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hFp
  rw [mul_sub, mul_one]
  linarith

private theorem geo_prob [Countable A] (hT : ∀ s ∈ T, -s ∈ T) (hp : 0 ≤ p)
    (hμ : ∀ H, μ.real {η | Opn η H} = p ^ H.card) {m : ℕ} (w : ℕ → A) :
    μ.real {η | Geo T η m w} ≤
      p ^ m * (1 - ∑ x ∈ (Tri m).sigma fun t => (Finset.univ : Finset (Fin t.2.2 → T)),
        swt T p m w x) := by
  classical
  by_cases hw : Set.InjOn w (Set.Iic m)
  · exact geo_prob_inj hT hp hμ w hw
  have h0 : {η : Sym2 A → Bool | Geo T η m w} = ∅ := by
    ext η; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => hw h.injOn
  rw [h0, measureReal_empty]
  refine mul_nonneg (pow_nonneg hp m) (sub_nonneg.mpr ?_)
  obtain ⟨u, u', hlt, hu', he⟩ : ∃ u u', u < u' ∧ u' ≤ m ∧ w u = w u' := by
    simp only [Set.InjOn, Set.mem_Iic] at hw
    push Not at hw
    obtain ⟨a, ha, b, hb, he, hne⟩ := hw
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hb, he⟩
    · exact ⟨b, a, h, ha, he.symm⟩
  let x₀ : Σ t : ℕ × ℕ × ℕ, Fin t.2.2 → T := ⟨(u, u', 0), fun e => e.elim0⟩
  have hle : ∀ x ∈ (Tri m).sigma fun t => (Finset.univ : Finset (Fin t.2.2 → T)),
      swt T p m w x ≤ if x = x₀ then 1 else 0 := by
    intro x _
    by_cases hx : x = x₀
    · rw [ite_eq_left hx, hx, swt]
      split_ifs
      · have := pen_nonneg (T := T) hp m u u' 0 w (path (w u') x₀.2)
        simp only [x₀, pow_zero, one_mul]
        linarith
      · exact zero_le_one
    · rw [ite_eq_right hx, swt]
      split_ifs
      · have hne : ¬(x.1.2.2 = 0 ∧ u = x.1.1 ∧ u' = x.1.2.1) := by
          rintro ⟨h1, h2, h3⟩
          apply hx
          obtain ⟨⟨i, j, ℓ⟩, ζ⟩ := x
          simp only at h1 h2 h3
          subst h1 h2 h3
          simp only [x₀]
          congr 1
          funext e; exact e.elim0
        have := one_le_pen_of_ww (T := T) hp m x.1.1 x.1.2.1 x.1.2.2 w
          (path (w x.1.2.1) x.2) hlt hu' he hne
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp _) (by linarith)
      · exact le_rfl
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp
end Geo

section Sphere
variable {A : Type*} [AddCommGroup A] [DecidableEq A] {T : Finset A} {G : SimpleGraph A}

omit [DecidableEq A] in
private theorem path_of_fun (z : ℕ → A) (n : ℕ) (hz : ∀ t < n, z (t + 1) - z t ∈ T) :
    ∃ γ : Fin n → T, ∀ t ≤ n, path (z 0) γ t = z t := by
  refine ⟨fun e => ⟨z (e.val + 1) - z e.val, hz _ e.2⟩, fun t => ?_⟩
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have := path_succ (z 0) (fun e : Fin n => (⟨z (e.val + 1) - z e.val, hz _ e.2⟩ : T)) ⟨t, ht⟩
    simp only at this
    rw [this, ih (by omega)]; abel

omit [DecidableEq A] in
private theorem ball_path (hGT : ∀ x y, G.Adj x y ↔ y - x ∈ T) (η : Sym2 A → Bool) (v : A) (k : ℕ)
    (x : A) (hx : x ∈ ball G η v k) :
    ∃ r ≤ k, ∃ z : ℕ → A, z 0 = v ∧ z r = x ∧
      ∀ t < r, z (t + 1) - z t ∈ T ∧ η s(z t, z (t + 1)) = true := by
  induction k generalizing x with
  | zero => exact ⟨0, le_rfl, fun _ => v, rfl, hx.symm, by simp⟩
  | succ k ih =>
    rcases hx with hx | ⟨y, hy, hadj, ho⟩
    · obtain ⟨r, hr, z, h⟩ := ih x hx
      exact ⟨r, by omega, z, h⟩
    · obtain ⟨r, hr, z, h0, h1, h2⟩ := ih y hy
      refine ⟨r + 1, by omega, fun t => if t ≤ r then z t else x, by simp [h0], by simp, ?_⟩
      intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · simp only [ite_eq_left (by omega : t ≤ r), ite_eq_left (by omega : t + 1 ≤ r)]
        exact h2 t h
      · subst h
        simp only [le_refl, ite_true, ite_eq_right (by omega : ¬ t + 1 ≤ t), h1]
        exact ⟨(hGT y x).mp hadj, ho⟩

omit [DecidableEq A] in
private theorem ball_along (hGT : ∀ x y, G.Adj x y ↔ y - x ∈ T) (η : Sym2 A → Bool) (v : A)
    (z : ℕ → A) (r a : ℕ) (h0 : z 0 ∈ ball G η v a)
    (h : ∀ t < r, z (t + 1) - z t ∈ T ∧ η s(z t, z (t + 1)) = true) :
    z r ∈ ball G η v (a + r) := by
  induction r with
  | zero => exact h0
  | succ r ih =>
    exact ball_step (ih fun t ht => h t (by omega)) ((hGT _ _).mpr (h r (by omega)).1)
      (h r (by omega)).2

private theorem sphere_geo (hT : ∀ s ∈ T, -s ∈ T) (hGT : ∀ x y, G.Adj x y ↔ y - x ∈ T)
    (η : Sym2 A → Bool) (v x : A) (m : ℕ) (h1 : x ∈ ball G η v (m + 1))
    (h2 : x ∉ ball G η v m) :
    ∃ γ : Fin (m + 1) → T, path v γ (m + 1) = x ∧ Geo T η (m + 1) (path v γ) := by
  obtain ⟨r, hr, z, hz0, hzr, hz⟩ := ball_path hGT η v (m + 1) x h1
  have hr' : r = m + 1 := by
    by_contra hne
    have := ball_along hGT η v z r 0 (by rw [hz0]; rfl) hz
    rw [hzr] at this
    exact h2 (ball_mono (by omega) this)
  subst hr'
  obtain ⟨γ, hγ⟩ := path_of_fun (T := T) z (m + 1) fun t ht => (hz t ht).1
  rw [hz0] at hγ
  refine ⟨γ, by rw [hγ _ le_rfl, hzr], ?_, ?_⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := mem_seg.mp he
    rw [hγ t (by omega), hγ (t + 1) (by omega)]
    exact (hz t ht).2
  · intro i j ℓ hij hj hℓ y hy0 hyℓ hyT hyo
    rw [hγ j hj] at hy0
    rw [hγ i (by omega)] at hyℓ
    have hi : z i ∈ ball G η v (0 + i) :=
      ball_along hGT η v z i 0 (by rw [hz0]; rfl) fun t ht => hz t (by omega)
    have hback : y (ℓ - ℓ) ∈ ball G η v (0 + i + ℓ) := by
      refine ball_along hGT η v (fun t => y (ℓ - t)) ℓ (0 + i) (by simpa [hyℓ] using hi) ?_
      intro t ht
      have h3 := hyT (ℓ - (t + 1)) (by omega)
      have h4 := hyo _ (mem_seg.mpr ⟨ℓ - (t + 1), by omega, rfl⟩)
      have h5 : ℓ - (t + 1) + 1 = ℓ - t := by omega
      rw [h5] at h3 h4
      refine ⟨?_, by rw [Sym2.eq_swap]; exact h4⟩
      have := hT _ h3
      rwa [neg_sub] at this
    rw [Nat.sub_self, hy0] at hback
    have h6 := ball_along hGT η v (fun t => z (j + t)) (m + 1 - j) (0 + i + ℓ) hback fun t ht => by
      have := hz (j + t) (by omega)
      rwa [add_assoc] at this
    simp only [Nat.add_sub_cancel' hj, hzr] at h6
    exact h2 (ball_mono (by omega) h6)

private theorem sphere_sum (μ : Measure (Sym2 A → Bool)) (hT : ∀ s ∈ T, -s ∈ T)
    (hGT : ∀ x y, G.Adj x y ↔ y - x ∈ T) (v : A) (m : ℕ) :
    ∑' x : A, μ {η | x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m} ≤
      ∑ γ : Fin (m + 1) → T, μ {η | Geo T η (m + 1) (path v γ)} := by
  have h1 : ∀ x : A, μ {η | x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m} ≤
      ∑ γ : Fin (m + 1) → T, if x = path v γ (m + 1) then
        μ {η | Geo T η (m + 1) (path v γ)} else 0 := by
    intro x
    have hsub : {η : Sym2 A → Bool | x ∈ ball G η v (m + 1) ∧ x ∉ ball G η v m} ⊆
        ⋃ γ ∈ (Finset.univ : Finset (Fin (m + 1) → T)),
          {η | x = path v γ (m + 1) ∧ Geo T η (m + 1) (path v γ)} := by
      rintro η ⟨h1, h2⟩
      obtain ⟨γ, h3, h4⟩ := sphere_geo hT hGT η v x m h1 h2
      simp only [Set.mem_iUnion]
      exact ⟨γ, Finset.mem_univ _, h3.symm, h4⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine Finset.sum_le_sum fun γ _ => ?_
    by_cases h : x = path v γ (m + 1)
    · simp only [h, true_and, ite_true]; exact le_rfl
    · simp [h]
  refine (tsum_le_tsum h1).trans ?_
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact Finset.sum_le_sum fun γ _ => (tsum_ite_eq _ _).le
end Sphere

section Law
variable {A : Type*} [AddCommGroup A] [DecidableEq A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableAdd₂ A] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {S : Finset A} {X : ℕ → Ω → A}

omit [AddCommGroup A] [DecidableEq A] [MeasurableAdd₂ A] in
private theorem ae_mem (hS : S.Nonempty) (hXm : ∀ j, Measurable (X j))
    (hX : ∀ j, ∀ a ∈ S, P.real (X j ⁻¹' {a}) = (S.card : ℝ)⁻¹) (j : ℕ) :
    ∀ᵐ ω ∂P, X j ω ∈ S := by
  have h1 : P.real (⋃ a ∈ S, X j ⁻¹' {a}) = 1 := by
    rw [measureReal_biUnion_finset]
    · rw [Finset.sum_congr rfl (hX j), Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by exact_mod_cast hS.card_pos.ne')
    · intro a _ b _ hab
      exact Disjoint.preimage _ (by simpa using hab)
    · intro a _; exact hXm j (measurableSet_singleton a)
  have h2 : P (⋃ a ∈ S, X j ⁻¹' {a}) = 1 := by
    rw [← ofReal_measureReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]
  have h3 := (prob_compl_eq_zero_iff (Finset.measurableSet_biUnion S fun a _ =>
    hXm j (measurableSet_singleton a))).mpr h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h3] with ω hω
  simpa using hω

/-- The law of the sum of `n` independent uniform steps. -/
private theorem sum_law (hS : S.Nonempty) (hXm : ∀ j, Measurable (X j)) (hXi : iIndepFun X P)
    (hX : ∀ j, ∀ a ∈ S, P.real (X j ⁻¹' {a}) = (S.card : ℝ)⁻¹) (n : ℕ) (x : A) :
    P.real {ω | x + ∑ j ∈ Finset.range n, X j ω = 0} = nWalk S n x / (S.card : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x = 0 <;> simp [nWalk, hx]
  | succ n ih =>
    have hSm : Measurable fun ω => ∑ j ∈ Finset.range n, X j ω :=
      Finset.measurable_sum _ fun j _ => hXm j
    have hind : IndepFun (fun ω => ∑ j ∈ Finset.range n, X j ω) (X n) P := by
      have := hXi.indepFun_finsetSum_of_notMem hXm (s := Finset.range n) (i := n) (by simp)
      convert this using 1
      ext ω; simp
    have h1 : P.real {ω | x + ∑ j ∈ Finset.range (n + 1), X j ω = 0} =
        P.real (⋃ a ∈ S, ((fun ω => ∑ j ∈ Finset.range n, X j ω) ⁻¹' {-(x + a)} ∩
          X n ⁻¹' {a})) := by
      refine measureReal_congr ?_
      filter_upwards [ae_mem hS hXm hX n] with ω hω
      change (x + ∑ j ∈ Finset.range (n + 1), X j ω = 0) ↔ ω ∈ ⋃ a ∈ S, _
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.sum_range_succ]
      constructor
      · intro h
        refine ⟨X n ω, hω, ?_, rfl⟩
        rw [eq_neg_iff_add_eq_zero, ← h]; abel
      · rintro ⟨a, -, h2, h3⟩
        rw [h2, h3]; abel
    rw [h1, measureReal_biUnion_finset]
    · rw [nWalk, Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h2 := hind.measure_inter_preimage_eq_mul {-(x + a)} {a}
        (measurableSet_singleton _) (measurableSet_singleton _)
      have h3 : P.real ((fun ω => ∑ j ∈ Finset.range n, X j ω) ⁻¹' {-(x + a)}) =
          nWalk S n (x + a) / (S.card : ℝ) ^ n := by
        rw [← ih (x + a)]
        congr 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        rw [eq_neg_iff_add_eq_zero, add_comm]
      rw [measureReal_def, h2, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, h3,
        hX n a ha, pow_succ]
      rw [div_mul_eq_div_div, div_eq_mul_inv (nWalk S n (x + a) / _)]
    · intro a _ b _ hab
      refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
      exact Disjoint.preimage _ (by simpa using hab)
    · intro a _
      exact (hSm (measurableSet_singleton _)).inter (hXm n (measurableSet_singleton _))

end Law

section Law
variable {A : Type*} [AddCommGroup A] [DecidableEq A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableAdd₂ A] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {S : Finset A} {X : ℕ → Ω → A}

omit [AddCommGroup A] [DecidableEq A] [MeasurableAdd₂ A] in
private theorem integral_law (hS : S.Nonempty) (hXm : ∀ j, Measurable (X j))
    (hX : ∀ j, ∀ a ∈ S, P.real (X j ⁻¹' {a}) = (S.card : ℝ)⁻¹) (j : ℕ) (f : A → ℝ) :
    ∫ ω, f (X j ω) ∂P = (∑ a ∈ S, f a) / S.card := by
  have h1 : (fun ω => f (X j ω)) =ᵐ[P]
      fun ω => ∑ a ∈ S, (X j ⁻¹' {a}).indicator (fun _ => f a) ω := by
    filter_upwards [ae_mem hS hXm hX j] with ω hω
    rw [Finset.sum_eq_single_of_mem (X j ω) hω]
    · simp
    · intro b _ hb
      exact Set.indicator_of_notMem (by simpa using hb.symm) _
  rw [integral_congr_ae h1, integral_finsetSum]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_indicator_const _ (hXm j (measurableSet_singleton a)), hX j a ha, smul_eq_mul,
      div_eq_inv_mul]
  · intro a _
    exact (integrable_const _).indicator (hXm j (measurableSet_singleton a))
end Law

/-- independent uniform steps exist -/
private theorem exists_steps (S : Finset ℤ) (hS : S.Nonempty) :
    ∃ (P : Measure (ℕ → ℤ)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℤ) → ℤ),
      (∀ j, Measurable (X j)) ∧ iIndepFun X P ∧ (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      ∀ j, ∀ a ∈ S, P.real (X j ⁻¹' {a}) = (S.card : ℝ)⁻¹ := by
  let ν : Measure ℤ := Measure.uniformOfFinset S
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.uniformOfFinset]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hS.card_pos.ne') (by simp)
  refine ⟨Measure.infinitePi fun _ : ℕ => ν, inferInstance, fun j ω => ω j,
    fun j => measurable_pi_apply j, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) fun _ => measurable_id
  · intro j
    refine ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).map_eq.trans
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).map_eq.symm
  · intro j a ha
    have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).measure_preimage
      (measurableSet_singleton a).nullMeasurableSet
    have h2 : ν {a} = (S.card : ENNReal)⁻¹ := Measure.uniformOfFinset_apply_singleton_of_mem ha
    rw [measureReal_def]
    change (Measure.infinitePi (fun _ : ℕ => ν) (Function.eval j ⁻¹' {a})).toReal = _
    rw [h1, h2]
    simp

section Lazy
variable {A : Type*} [AddCommGroup A] [DecidableEq A]

private theorem nWalk_mono {S T : Finset A} (h : S ⊆ T) (n : ℕ) (x : A) :
    nWalk S n x ≤ nWalk T n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [nWalk]
    exact (Finset.sum_le_sum fun s _ => ih _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg h fun s _ _ => nWalk_nonneg _ _ _)

/-- Removing the lazy step costs at most one factor `n + 1` and one step. -/
private theorem nWalk_erase {Q : Finset A} (h0 : (0 : A) ∈ Q) (n : ℕ) (x : A) :
    nWalk Q (n + 1) x - (n + 1) * nWalk Q n x ≤ nWalk (Q.erase 0) (n + 1) x := by
  induction n generalizing x with
  | zero =>
    simp only [nWalk, Nat.cast_zero, zero_add, one_mul]
    rw [← Finset.add_sum_erase _ _ h0]
    simp
  | succ n ih =>
    have h1 : nWalk Q (n + 1 + 1) x =
        nWalk Q (n + 1) x + ∑ s ∈ Q.erase 0, nWalk Q (n + 1) (x + s) := by
      rw [nWalk, ← Finset.add_sum_erase _ _ h0, add_zero]
    have h2 : ∑ s ∈ Q.erase 0, nWalk Q n (x + s) ≤ nWalk Q (n + 1) x := by
      rw [nWalk]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun s _ _ => nWalk_nonneg _ _ _
    have h3 : ∑ s ∈ Q.erase 0, (nWalk Q (n + 1) (x + s) - (n + 1) * nWalk Q n (x + s)) ≤
        nWalk (Q.erase 0) (n + 1 + 1) x := by
      rw [nWalk]
      exact Finset.sum_le_sum fun s _ => ih _
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
    rw [h1]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

private theorem nWalk_succ_le_card (S : Finset A) (n : ℕ) (x : A) :
    nWalk S (n + 1) x ≤ (S.card : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    simp only [nWalk, pow_zero]
    calc ∑ s ∈ S, (if x + s = 0 then (1 : ℝ) else 0)
        ≤ ∑ s ∈ S, if s = -x then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun s _ => le_of_eq ?_
          simp only [add_comm x s, add_eq_zero_iff_eq_neg]
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> simp
  | succ n ih =>
    rw [nWalk, pow_succ']
    exact (Finset.sum_le_sum fun s _ => ih _).trans (by simp)
end Lazy

section Unimodal
/-- the one-dimensional step set -/
private def seg1 (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) R

private theorem seg1_symm (R : ℕ) : ∀ s ∈ seg1 R, -s ∈ seg1 R := by
  intro s hs; simp only [seg1, Finset.mem_Icc] at hs ⊢; omega

private theorem seg1_card (R : ℕ) : (seg1 R).card = 2 * R + 1 := by
  simp only [seg1, Int.card_Icc]; omega

private theorem sum_seg1 (R : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    ∑ s ∈ seg1 R, f (x + s) = ∑ t ∈ Finset.Icc (x - R) (x + R), f t := by
  refine Finset.sum_nbij' (fun s => x + s) (fun t => t - x) ?_ ?_ ?_ ?_ ?_
  · intro s hs; simp only [seg1, Finset.mem_Icc] at hs ⊢; omega
  · intro s hs; simp only [seg1, Finset.mem_Icc] at hs ⊢; omega
  · intro s _; simp
  · intro s _; simp
  · intro s _; rfl

private theorem nWalk_anti_step (R n : ℕ) (x : ℤ) (hx : 0 ≤ x) :
    nWalk (seg1 R) n (x + 1) ≤ nWalk (seg1 R) n x := by
  induction n generalizing x with
  | zero =>
    simp only [nWalk]
    rw [ite_eq_right (by omega : ¬ x + 1 = 0)]
    split_ifs <;> simp
  | succ n ih =>
    have hanti : ∀ k : ℕ, ∀ y : ℤ, 0 ≤ y →
        nWalk (seg1 R) n (y + k) ≤ nWalk (seg1 R) n y := by
      intro k
      induction k with
      | zero => intro y _; simp
      | succ k ihk =>
        intro y hy
        refine le_trans ?_ (ihk y hy)
        have := ih (y + k) (by omega)
        push_cast
        rwa [← add_assoc]
    have habs : ∀ a b : ℤ, |a| ≤ |b| → nWalk (seg1 R) n b ≤ nWalk (seg1 R) n a := by
      intro a b hab
      have h1 : ∀ c : ℤ, nWalk (seg1 R) n |c| = nWalk (seg1 R) n c := by
        intro c
        rcases abs_choice c with h | h
        · rw [h]
        · rw [h, nWalk_neg (seg1_symm R)]
      rw [← h1 a, ← h1 b]
      have := hanti (|b| - |a|).toNat |a| (abs_nonneg a)
      rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
    simp only [nWalk]
    rw [sum_seg1, sum_seg1]
    have h1 : Finset.Icc (x - R) (x + R) = insert (x - R) (Finset.Icc (x - R + 1) (x + R)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc (x + 1 - R) (x + 1 + R) =
        insert (x + 1 + R) (Finset.Icc (x - R + 1) (x + R)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have := habs (x - R) (x + 1 + R) (by
      rw [abs_le, abs_of_nonneg (by omega : (0 : ℤ) ≤ x + 1 + R)]; constructor <;> omega)
    linarith

private theorem nWalk_le_zero (R n : ℕ) (x : ℤ) : nWalk (seg1 R) n x ≤ nWalk (seg1 R) n 0 := by
  have h : ∀ k : ℕ, nWalk (seg1 R) n (k : ℤ) ≤ nWalk (seg1 R) n 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; exact (nWalk_anti_step R n k (by omega)).trans ih
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx]; exact h _
  · rw [hx, nWalk_neg (seg1_symm R)]; exact h _

/-- the cube of steps, including the lazy one -/
private def cube (d R : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => seg1 R

private theorem cube_card (d R : ℕ) : (cube d R).card = (2 * R + 1) ^ d := by
  simp [cube, Fintype.card_piFinset, seg1_card]

private theorem cube_symm (d R : ℕ) : ∀ s ∈ cube d R, -s ∈ cube d R := by
  intro s hs
  simp only [cube, Fintype.mem_piFinset] at hs ⊢
  exact fun i => seg1_symm R _ (hs i)

private theorem zero_mem_cube (d R : ℕ) : (0 : Fin d → ℤ) ∈ cube d R := by
  simp [cube, Fintype.mem_piFinset, seg1]

private theorem nWalk_cube (d R n : ℕ) (x : Fin d → ℤ) :
    nWalk (cube d R) n x = ∏ c, nWalk (seg1 R) n (x c) := by
  induction n generalizing x with
  | zero =>
    simp only [nWalk]
    by_cases hx : x = 0
    · simp [hx]
    · rw [ite_eq_right hx]
      obtain ⟨c, hc⟩ := Function.ne_iff.mp hx
      exact (Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)).symm
  | succ n ih =>
    simp only [nWalk]
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun s _ => ih _
end Unimodal

section Harm
/-- harmonic sum with the convention `1 / 0 = 0` -/
private noncomputable def harm (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), 1 / (k : ℝ)

private theorem harm_nonneg (N : ℕ) : 0 ≤ harm N := Finset.sum_nonneg fun _ _ => by positivity

private theorem inv_sum_le {α : Type*} (s : Finset α) (f : α → ℕ) (N : ℕ)
    (hN : ∀ x ∈ s, f x ≤ N) (hf : ∀ x ∈ s, ∀ y ∈ s, f x ≠ 0 → f x = f y → x = y) :
    ∑ x ∈ s, 1 / (f x : ℝ) ≤ harm N := by
  have h1 : ∑ x ∈ s, 1 / (f x : ℝ) = ∑ x ∈ s.filter (fun x => f x ≠ 0), 1 / (f x : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rfl
    · have : f x = 0 := by simpa using h
      simp [this]
  have h2 : ∑ x ∈ s.filter (fun x => f x ≠ 0), 1 / (f x : ℝ) =
      ∑ k ∈ (s.filter (fun x => f x ≠ 0)).image f, 1 / (k : ℝ) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    exact hf x hx1 y (Finset.mem_filter.mp hy).1 hx2 hxy
  rw [h1, h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro k hk
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hN x (Finset.mem_filter.mp hx).1))

private theorem inv_sum_two {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → β → ℕ) (M N : ℕ) (hs : s.card ≤ M) (hN : ∀ x ∈ s, ∀ y ∈ t, f x y ≤ N)
    (hf : ∀ x ∈ s, ∀ y ∈ t, ∀ y' ∈ t, f x y ≠ 0 → f x y = f x y' → y = y') :
    ∑ x ∈ s, ∑ y ∈ t, 1 / (f x y : ℝ) ≤ M * harm N := by
  calc _ ≤ ∑ _x ∈ s, harm N := Finset.sum_le_sum fun x hx =>
        inv_sum_le t (f x) N (hN x hx) (hf x hx)
    _ = s.card * harm N := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (harm_nonneg N)

/-- bound for the total weight of the pairs of vertices of the walk with a shortcut -/
private theorem pairs_le (m i j ℓ : ℕ) (hij : i < j) (hj : j ≤ m) (hℓ : ℓ < j - i) :
    (∑ u ∈ Finset.range (m + 1), ∑ u' ∈ Finset.range (m + 1),
      (1 / ((u' - u : ℕ) : ℝ) + 1 / ((if u < u' then j - i + ℓ - (u' - u) else 0 : ℕ) : ℝ) +
        1 / ((i - u : ℕ) : ℝ) + 1 / ((u' - j : ℕ) : ℝ))) +
    (∑ u ∈ Finset.range (m + 1), ∑ s ∈ Finset.Ico 1 ℓ,
      (1 / ((i - u : ℕ) : ℝ) + 1 / ((u - j : ℕ) : ℝ) + 1 / ((j - u + s : ℕ) : ℝ) +
        1 / ((u - i + (ℓ - s) : ℕ) : ℝ))) +
    (∑ s ∈ Finset.Ico 1 ℓ, ∑ s' ∈ Finset.Ico 1 ℓ,
      (1 / ((s' - s : ℕ) : ℝ) + 1 / ((if s < s' then j - i + ℓ - (s' - s) else 0 : ℕ) : ℝ))) ≤
    10 * ((m + 1 : ℕ) * harm (2 * m)) := by
  have hr : (Finset.range (m + 1)).card ≤ m + 1 := by simp
  have hc : (Finset.Ico 1 ℓ).card ≤ m + 1 := by simp; omega
  have a1 := inv_sum_two (Finset.range (m + 1)) (Finset.range (m + 1)) (fun u u' => u' - u)
    (m + 1) (2 * m) hr (by intro x hx y hy; simp at hx hy; omega)
    (by intro x hx y hy y' hy'; omega)
  have a2 := inv_sum_two (Finset.range (m + 1)) (Finset.range (m + 1))
    (fun u u' => if u < u' then j - i + ℓ - (u' - u) else 0)
    (m + 1) (2 * m) hr (by intro x hx y hy; split_ifs <;> omega)
    (by intro x hx y hy y' hy'; split_ifs <;> omega)
  have a3 := inv_sum_two (Finset.range (m + 1)) (Finset.range (m + 1)) (fun _ u => i - u)
    (m + 1) (2 * m) hr (by intro x hx y hy; omega) (by intro x hx y hy y' hy'; omega)
  rw [Finset.sum_comm] at a3
  have a4 := inv_sum_two (Finset.range (m + 1)) (Finset.range (m + 1)) (fun _ u => u - j)
    (m + 1) (2 * m) hr (by intro x hx y hy; simp at hx hy; omega)
    (by intro x hx y hy y' hy'; omega)
  have b1 := inv_sum_two (Finset.Ico 1 ℓ) (Finset.range (m + 1)) (fun _ u => i - u)
    (m + 1) (2 * m) hc (by intro x hx y hy; omega) (by intro x hx y hy y' hy'; omega)
  rw [Finset.sum_comm] at b1
  have b2 := inv_sum_two (Finset.Ico 1 ℓ) (Finset.range (m + 1)) (fun _ u => u - j)
    (m + 1) (2 * m) hc (by intro x hx y hy; simp at hx hy; omega)
    (by intro x hx y hy y' hy'; omega)
  rw [Finset.sum_comm] at b2
  have b3 := inv_sum_two (Finset.range (m + 1)) (Finset.Ico 1 ℓ) (fun u s => j - u + s)
    (m + 1) (2 * m) hr (by intro x hx y hy; simp at hx hy; omega)
    (by intro x hx y hy y' hy'; omega)
  have b4 := inv_sum_two (Finset.range (m + 1)) (Finset.Ico 1 ℓ) (fun u s => u - i + (ℓ - s))
    (m + 1) (2 * m) hr (by intro x hx y hy; simp at hx hy; omega)
    (by intro x hx y hy y' hy'; simp at hy hy'; omega)
  have c1 := inv_sum_two (Finset.Ico 1 ℓ) (Finset.Ico 1 ℓ) (fun s s' => s' - s)
    (m + 1) (2 * m) hc (by intro x hx y hy; simp at hx hy; omega)
    (by intro x hx y hy y' hy'; omega)
  have c2 := inv_sum_two (Finset.Ico 1 ℓ) (Finset.Ico 1 ℓ)
    (fun s s' => if s < s' then j - i + ℓ - (s' - s) else 0)
    (m + 1) (2 * m) hc (by intro x hx y hy; split_ifs <;> omega)
    (by intro x hx y hy y' hy'; split_ifs <;> omega)
  simp only [Finset.sum_add_distrib] at *
  linarith

private theorem tri_inv_sq (m : ℕ) :
    ∑ t ∈ Tri m, 1 / ((t.2.1 - t.1 + t.2.2 : ℕ) : ℝ) ^ 2 ≤ (m + 1 : ℕ) * harm (2 * m) := by
  rw [Tri, Finset.sum_filter, Finset.sum_product]
  have h : ∀ i j : ℕ, ∑ ℓ ∈ Finset.range (m + 1),
      (if i < j ∧ ℓ < j - i then 1 / ((j - i + ℓ : ℕ) : ℝ) ^ 2 else 0) ≤ 1 / ((j - i : ℕ) : ℝ) := by
    intro i j
    by_cases hij : i < j
    · have hk : (0 : ℝ) < ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - i)
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ _ℓ ∈ (Finset.range (m + 1)).filter (fun ℓ => i < j ∧ ℓ < j - i),
            1 / ((j - i : ℕ) : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            push_cast
            gcongr
            simp
        _ ≤ ((j - i : ℕ) : ℝ) * (1 / ((j - i : ℕ) : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : ((Finset.range (m + 1)).filter (fun ℓ => i < j ∧ ℓ < j - i)).card ≤ j - i := by
              refine (Finset.card_le_card (t := Finset.range (j - i)) ?_).trans (by simp)
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
              exact hx.2.2
            exact_mod_cast this
        _ = _ := by field_simp
    · simp only [hij, false_and, ite_false, Finset.sum_const_zero]
      positivity
  calc _ ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), 1 / ((j - i : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_product]
        exact Finset.sum_le_sum fun j _ => h i j
    _ ≤ _ := inv_sum_two _ _ (fun i j => j - i) (m + 1) (2 * m) (by simp)
        (by intro x hx y hy; simp at hx hy; omega) (by intro x hx y hy y' hy'; omega)

private theorem tri_main (m N : ℕ) (hN : N ≤ m) (ρ : ℕ → ℝ) (hρ : ∀ k, 0 ≤ ρ k) :
    ((m - N : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, (((k + 1) / 2 : ℕ) : ℝ) * ρ k ≤
      ∑ t ∈ Tri m, ρ (t.2.1 - t.1 + t.2.2) := by
  let I : Finset (ℕ × Σ _ : ℕ, ℕ) := Finset.range (m - N) ×ˢ
    ((Finset.Icc 1 N).sigma fun k => Finset.range ((k + 1) / 2))
  let g : (ℕ × Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ := fun x => (x.1, x.1 + x.2.1 - x.2.2, x.2.2)
  have hI : ∀ x ∈ I, x.1 < m - N ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ N ∧ x.2.2 < (x.2.1 + 1) / 2 := by
    intro x hx
    simp only [I, Finset.mem_product, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx
    omega
  have h1 : ((m - N : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, (((k + 1) / 2 : ℕ) : ℝ) * ρ k =
      ∑ x ∈ I, ρ x.2.1 := by
    simp only [I]
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun k _ => by simp
  have h2 : ∑ x ∈ I, ρ x.2.1 = ∑ t ∈ I.image g, ρ (t.2.1 - t.1 + t.2.2) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have := hI x hx
      simp only [g]
      congr 1; omega
    · rintro ⟨i, k, a⟩ hx ⟨i', k', a'⟩ hy hxy
      have h3 := hI _ hx
      have h4 := hI _ hy
      simp only [g, Prod.mk.injEq] at hxy h3 h4
      obtain ⟨rfl, h5, rfl⟩ := hxy
      have : k = k' := by omega
      subst this; rfl
  rw [h1, h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hρ _
  intro t ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  have := hI x hx
  rw [mem_Tri]
  simp only [g]
  omega
end Harm

section Joint
variable {A : Type*} [AddCommGroup A] [DecidableEq A] {T : Finset A}

private theorem mem_blk {n a b : ℕ} {e : Fin n} :
    e ∈ blk n a b ↔ a ≤ e.val ∧ e.val < b := by simp [blk]

private theorem blk_card {n a b : ℕ} (hb : b ≤ n) : (blk n a b).card = b - a := by
  have : (blk n a b).map Fin.valEmbedding = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_map, mem_blk, Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

omit [DecidableEq A] in
private theorem path_sub (v : A) {n : ℕ} (γ : Fin n → T) {a b : ℕ} (hab : a ≤ b) :
    path v γ b - path v γ a = stepSum γ (blk n a b) := by
  have h1 : blk n 0 b = blk n 0 a ∪ blk n a b := by
    ext e; simp only [Finset.mem_union, mem_blk]; omega
  have h2 : Disjoint (blk n 0 a) (blk n a b) := by
    refine Finset.disjoint_left.mpr fun e h h' => ?_
    rw [mem_blk] at h h'; omega
  have h3 : stepSum γ (blk n 0 b) = stepSum γ (blk n 0 a) + stepSum γ (blk n a b) := by
    rw [h1]; exact Finset.sum_union h2
  rw [path, path, h3]; abel

/-- steps `a ≤ e < b` of the walk and `c ≤ e < d` of the shortcut -/
private def dbl (m ℓ a b c d : ℕ) : Finset (Fin m ⊕ Fin ℓ) := (blk m a b).disjSum (blk ℓ c d)

private theorem mem_dbl_inl {m ℓ a b c d : ℕ} {e : Fin m} :
    Sum.inl e ∈ dbl m ℓ a b c d ↔ a ≤ e.val ∧ e.val < b := by
  simp [dbl, mem_blk]

private theorem mem_dbl_inr {m ℓ a b c d : ℕ} {e : Fin ℓ} :
    Sum.inr e ∈ dbl m ℓ a b c d ↔ c ≤ e.val ∧ e.val < d := by
  simp [dbl, mem_blk]

private theorem dbl_card {m ℓ a b c d : ℕ} (hb : b ≤ m) (hd : d ≤ ℓ) :
    (dbl m ℓ a b c d).card = (b - a) + (d - c) := by
  rw [dbl, Finset.card_disjSum, blk_card hb, blk_card hd]

omit [DecidableEq A] in
private theorem stepSum_dbl {m ℓ a b c d : ℕ} (ξ : Fin m ⊕ Fin ℓ → T) :
    stepSum ξ (dbl m ℓ a b c d) = stepSum (fun e => ξ (Sum.inl e)) (blk m a b) +
      stepSum (fun e => ξ (Sum.inr e)) (blk ℓ c d) := by
  simp only [stepSum, dbl, Finset.sum_disjSum]

private theorem dbl_subset {m ℓ a b c d a' b' c' d' : ℕ} (h1 : a < b → a' ≤ a ∧ b ≤ b')
    (h2 : c < d → c' ≤ c ∧ d ≤ d') : dbl m ℓ a b c d ⊆ dbl m ℓ a' b' c' d' := by
  rintro (e | e) he
  · rw [mem_dbl_inl] at he ⊢; omega
  · rw [mem_dbl_inr] at he ⊢; omega

private theorem dbl_disjoint {m ℓ a b a' b' c' d' : ℕ} (h : b ≤ a' ∨ b' ≤ a) :
    Disjoint (dbl m ℓ a b 0 0) (dbl m ℓ a' b' c' d') := by
  refine Finset.disjoint_left.mpr ?_
  rintro (e | e) he he'
  · rw [mem_dbl_inl] at he he'; omega
  · rw [mem_dbl_inr] at he; omega

variable {Q : ℝ} {K : ℕ} {p Λ : ℝ}

section Pair
variable (hT : ∀ s ∈ T, -s ∈ T) (hV : 0 < T.card) (hQ : 0 ≤ Q) (hp : 0 ≤ p)
    (hΛ : ∀ k ≤ K, (p * T.card) ^ k ≤ Λ)
    (hq : ∀ k, 1 ≤ k → k ≤ K → ∀ x, nWalk T k x ≤ (T.card : ℝ) ^ k * (Q / (k : ℝ) ^ 2))
include hT hV hQ hp hΛ hq

private theorem pair_loop {m ℓ : ℕ} (D L : Finset (Fin m ⊕ Fin ℓ)) (arg : (Fin m ⊕ Fin ℓ → T) → A)
    (harg : ∀ ξ, stepSum ξ L = 0 → arg ξ = stepSum ξ D ∨ arg ξ = -stepSum ξ D)
    (hDL : D ⊆ L) (hD1 : 1 ≤ D.card) (hlt : D.card < L.card) (hK : m + ℓ + m ≤ K) {g : ℝ}
    (hg : 1 / (D.card : ℝ) + 1 / ((L.card - D.card : ℕ) : ℝ) ≤ g) :
    ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) * nWalk T 0 (stepSum ξ L) * gr T p m (arg ξ) ≤
      Λ * (8 * Q ^ 2 / (L.card : ℝ) ^ 2) * g := by
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) (hΛ 0 (Nat.zero_le _))
  have h := loop_weight (m := m) hT hV hQ hp hΛ hq D L hDL hD1 hlt (by simpa using hK)
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  refine (le_of_eq ?_).trans (h.trans (mul_le_mul_of_nonneg_left hg (by positivity)))
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hz : stepSum ξ L = 0
  · rcases harg ξ hz with h1 | h1
    · rw [h1]; rfl
    · rw [h1, gr_neg hT]; rfl
  · simp [nWalk, hz]

private theorem pair_tail {m ℓ : ℕ} (D L B : Finset (Fin m ⊕ Fin ℓ)) (arg : (Fin m ⊕ Fin ℓ → T) → A)
    (harg : ∀ ξ, stepSum ξ L = 0 → arg ξ = stepSum ξ D ∨ arg ξ = -stepSum ξ D)
    (hB : B ⊆ D) (hBL : Disjoint B L) (hB1 : 1 ≤ B.card) (hL1 : 1 ≤ L.card)
    (hK : m + ℓ + m ≤ K) {g : ℝ} (hg : 1 / (B.card : ℝ) ≤ g) :
    ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) * nWalk T 0 (stepSum ξ L) * gr T p m (arg ξ) ≤
      Λ * (8 * Q ^ 2 / (L.card : ℝ) ^ 2) * g := by
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) (hΛ 0 (Nat.zero_le _))
  have h := tail_weight (m := m) hV hQ hp hΛ hq D L B hB hBL hB1 hL1 (by simpa using hK)
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  refine (le_of_eq ?_).trans (h.trans (mul_le_mul_of_nonneg_left hg (by positivity)))
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hz : stepSum ξ L = 0
  · rcases harg ξ hz with h1 | h1
    · rw [h1]; rfl
    · rw [h1, gr_neg hT]; rfl
  · simp [nWalk, hz]

variable {m i j ℓ : ℕ} (hij : i < j) (hj : j ≤ m) (hℓ : ℓ < j - i) (hK : 3 * m ≤ K) (v : A)
include hij hj hℓ hK

/-- two vertices of the walk -/
private theorem pair_ww {u u' : ℕ} (hu : u < u') (hu' : u' ≤ m) (hne : ¬(ℓ = 0 ∧ u = i ∧ u' = j)) :
    ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) * nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)) *
        gr T p m (path v (fun e => ξ (Sum.inl e)) u' - path v (fun e => ξ (Sum.inl e)) u) ≤
      Λ * (8 * Q ^ 2 / ((j - i + ℓ : ℕ) : ℝ) ^ 2) *
        (1 / ((u' - u : ℕ) : ℝ) + 1 / ((if u < u' then j - i + ℓ - (u' - u) else 0 : ℕ) : ℝ) +
        1 / ((i - u : ℕ) : ℝ) + 1 / ((u' - j : ℕ) : ℝ)) := by
  have hL : (dbl m ℓ i j 0 ℓ).card = j - i + ℓ := by rw [dbl_card hj le_rfl]; omega
  have n1 : (0 : ℝ) ≤ 1 / ((u' - u : ℕ) : ℝ) := by positivity
  have n2 : (0 : ℝ) ≤ 1 / ((if u < u' then j - i + ℓ - (u' - u) else 0 : ℕ) : ℝ) := by positivity
  have n3 : (0 : ℝ) ≤ 1 / ((i - u : ℕ) : ℝ) := by positivity
  have n4 : (0 : ℝ) ≤ 1 / ((u' - j : ℕ) : ℝ) := by positivity
  have harg : ∀ ξ : Fin m ⊕ Fin ℓ → T, stepSum ξ (dbl m ℓ i j 0 ℓ) = 0 →
      path v (fun e => ξ (Sum.inl e)) u' - path v (fun e => ξ (Sum.inl e)) u =
        stepSum ξ (dbl m ℓ u u' 0 0) ∨
      path v (fun e => ξ (Sum.inl e)) u' - path v (fun e => ξ (Sum.inl e)) u =
        -stepSum ξ (dbl m ℓ u u' 0 0) := by
    intro ξ _
    left
    rw [path_sub _ _ hu.le, stepSum_dbl]
    simp [stepSum, blk]
  rw [← hL] at n2 ⊢
  by_cases h1 : i ≤ u ∧ u' ≤ j
  · have hc : (dbl m ℓ u u' 0 0).card = u' - u := by rw [dbl_card hu' (by omega)]; omega
    refine pair_loop hT hV hQ hp hΛ hq (dbl m ℓ u u' 0 0) _ _ harg
      (dbl_subset (by omega) (by omega)) (by omega) (by omega) (by omega) ?_
    rw [hc, hL, ite_eq_left hu] at *
    linarith
  · by_cases h2 : u < i
    · have hc : (dbl m ℓ u (min u' i) 0 0).card = min u' i - u := by
        rw [dbl_card (by omega) (by omega)]; omega
      refine pair_tail hT hV hQ hp hΛ hq (dbl m ℓ u u' 0 0) _ (dbl m ℓ u (min u' i) 0 0) _ harg
        (dbl_subset (by omega) (by omega)) (dbl_disjoint (by omega)) (by omega) (by omega)
        (by omega) ?_
      rw [hc]
      rcases min_choice u' i with h3 | h3 <;> rw [h3] <;> linarith
    · have hc : (dbl m ℓ (max u j) u' 0 0).card = u' - max u j := by
        rw [dbl_card (by omega) (by omega)]; omega
      refine pair_tail hT hV hQ hp hΛ hq (dbl m ℓ u u' 0 0) _ (dbl m ℓ (max u j) u' 0 0) _ harg
        (dbl_subset (by omega) (by omega)) (dbl_disjoint (by omega)) (by omega) (by omega)
        (by omega) ?_
      rw [hc]
      rcases max_choice u j with h3 | h3 <;> rw [h3] <;> linarith

/-- a vertex of the walk and one of the shortcut -/
private theorem pair_wz {u s : ℕ} (hu : u ≤ m) (hs : s ∈ Finset.Ico 1 ℓ) :
    ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) * nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)) *
        gr T p m (path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s -
          path v (fun e => ξ (Sum.inl e)) u) ≤
      Λ * (8 * Q ^ 2 / ((j - i + ℓ : ℕ) : ℝ) ^ 2) *
        (1 / ((i - u : ℕ) : ℝ) + 1 / ((u - j : ℕ) : ℝ) + 1 / ((j - u + s : ℕ) : ℝ) +
        1 / ((u - i + (ℓ - s) : ℕ) : ℝ)) := by
  obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
  have hL : (dbl m ℓ i j 0 ℓ).card = j - i + ℓ := by rw [dbl_card hj le_rfl]; omega
  have n1 : (0 : ℝ) ≤ 1 / ((i - u : ℕ) : ℝ) := by positivity
  have n2 : (0 : ℝ) ≤ 1 / ((u - j : ℕ) : ℝ) := by positivity
  have n3 : (0 : ℝ) ≤ 1 / ((j - u + s : ℕ) : ℝ) := by positivity
  have n4 : (0 : ℝ) ≤ 1 / ((u - i + (ℓ - s) : ℕ) : ℝ) := by positivity
  have hz : ∀ ξ : Fin m ⊕ Fin ℓ → T,
      path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s =
        path v (fun e => ξ (Sum.inl e)) j + stepSum (fun e => ξ (Sum.inr e)) (blk ℓ 0 s) :=
    fun ξ => rfl
  rw [← hL]
  by_cases h1 : u ≤ j
  · have harg : ∀ ξ : Fin m ⊕ Fin ℓ → T, stepSum ξ (dbl m ℓ i j 0 ℓ) = 0 →
        path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s -
          path v (fun e => ξ (Sum.inl e)) u = stepSum ξ (dbl m ℓ u j 0 s) ∨
        path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s -
          path v (fun e => ξ (Sum.inl e)) u = -stepSum ξ (dbl m ℓ u j 0 s) := by
      intro ξ _
      left
      rw [stepSum_dbl, ← path_sub v _ h1, hz]
      abel
    by_cases h2 : u < i
    · have hc : (dbl m ℓ u i 0 0).card = i - u := by
        rw [dbl_card (by omega) (by omega)]; omega
      refine pair_tail hT hV hQ hp hΛ hq (dbl m ℓ u j 0 s) _ (dbl m ℓ u i 0 0) _ harg
        (dbl_subset (by omega) (by omega)) (dbl_disjoint (by omega)) (by omega) (by omega)
        (by omega) ?_
      rw [hc]; linarith
    · have hc : (dbl m ℓ u j 0 s).card = j - u + s := by
        rw [dbl_card (by omega) (by omega)]; omega
      refine pair_loop hT hV hQ hp hΛ hq (dbl m ℓ u j 0 s) _ _ harg
        (dbl_subset (by omega) (by omega)) (by omega) (by omega) (by omega) ?_
      have h3 : j - i + ℓ - (j - u + s) = u - i + (ℓ - s) := by omega
      rw [hc, hL, h3]
      linarith
  · have harg : ∀ ξ : Fin m ⊕ Fin ℓ → T, stepSum ξ (dbl m ℓ i j 0 ℓ) = 0 →
        path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s -
          path v (fun e => ξ (Sum.inl e)) u = stepSum ξ (dbl m ℓ i u s ℓ) ∨
        path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s -
          path v (fun e => ξ (Sum.inl e)) u = -stepSum ξ (dbl m ℓ i u s ℓ) := by
      intro ξ h0
      right
      have h3 := path_sub (0 : A) (fun e => ξ (Sum.inr e)) hs2.le
      have h4 := path_sub (0 : A) (fun e => ξ (Sum.inr e)) (Nat.zero_le s)
      have h5 := path_sub (0 : A) (fun e => ξ (Sum.inr e)) (Nat.zero_le ℓ)
      rw [stepSum_dbl, ← path_sub v _ (by omega : i ≤ j), ← h5] at h0
      rw [stepSum_dbl, ← path_sub v _ (by omega : i ≤ u), hz, ← h3, ← h4]
      refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h0)
      abel
    have hc : (dbl m ℓ j u 0 0).card = u - j := by
      rw [dbl_card (by omega) (by omega)]; omega
    refine pair_tail hT hV hQ hp hΛ hq (dbl m ℓ i u s ℓ) _ (dbl m ℓ j u 0 0) _ harg
      (dbl_subset (by omega) (by omega)) (dbl_disjoint (by omega)) (by omega) (by omega)
      (by omega) ?_
    rw [hc]; linarith

/-- two vertices of the shortcut -/
private theorem pair_zz {s s' : ℕ} (hs : s ∈ Finset.Ico 1 ℓ) (hs' : s' ∈ Finset.Ico 1 ℓ)
    (hlt : s < s') :
    ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) * nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)) *
        gr T p m (path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s' -
          path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s) ≤
      Λ * (8 * Q ^ 2 / ((j - i + ℓ : ℕ) : ℝ) ^ 2) *
        (1 / ((s' - s : ℕ) : ℝ) +
          1 / ((if s < s' then j - i + ℓ - (s' - s) else 0 : ℕ) : ℝ)) := by
  obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
  obtain ⟨hs1', hs2'⟩ := Finset.mem_Ico.mp hs'
  have hL : (dbl m ℓ i j 0 ℓ).card = j - i + ℓ := by rw [dbl_card hj le_rfl]; omega
  have hc : (dbl m ℓ 0 0 s s').card = s' - s := by
    rw [dbl_card (by omega) (by omega)]; omega
  rw [← hL]
  refine pair_loop hT hV hQ hp hΛ hq (dbl m ℓ 0 0 s s') _ _ ?_
    (dbl_subset (by omega) (by omega)) (by omega) (by omega) (by omega) ?_
  · intro ξ _
    left
    rw [stepSum_dbl, path_sub _ _ hlt.le]
    simp [stepSum, blk]
  · rw [hc, hL, ite_eq_left hlt]

end Pair

end Joint

section Main
variable {A : Type*} [AddCommGroup A] [DecidableEq A] {T : Finset A}

private theorem swap_two {ι α β : Type*} [Fintype ι] (s : Finset α) (t : Finset β) (W : ι → ℝ)
    (f : α → β → ι → ℝ) (g : α → β → ℝ) (c : ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ t, ∑ ξ, W ξ * f a b ξ ≤ c * g a b) :
    ∑ ξ, W ξ * ∑ a ∈ s, ∑ b ∈ t, f a b ξ ≤ c * ∑ a ∈ s, ∑ b ∈ t, g a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun b hb => h a ha b hb

variable {Q : ℝ} {K : ℕ} {p Λ : ℝ}
variable (hT : ∀ s ∈ T, -s ∈ T) (hV : 0 < T.card) (hQ : 0 ≤ Q) (hp : 0 ≤ p)
    (hΛ : ∀ k ≤ K, (p * T.card) ^ k ≤ Λ)
    (hq : ∀ k, 1 ≤ k → k ≤ K → ∀ x, nWalk T k x ≤ (T.card : ℝ) ^ k * (Q / (k : ℝ) ^ 2))
include hT hV hQ hp hΛ hq

private theorem pen_sum {m i j ℓ : ℕ} (hij : i < j) (hj : j ≤ m) (hℓ : ℓ < j - i) (hK : 3 * m ≤ K)
    (v : A) :
    ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) * nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)) *
        pen T p m i j ℓ (path v (fun e => ξ (Sum.inl e)))
          (path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e))) ≤
      Λ * (8 * Q ^ 2 / ((j - i + ℓ : ℕ) : ℝ) ^ 2) * (10 * ((m + 1 : ℕ) * harm (2 * m))) := by
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) (hΛ 0 (Nat.zero_le _))
  have hc0 : 0 ≤ Λ * (8 * Q ^ 2 / ((j - i + ℓ : ℕ) : ℝ) ^ 2) := by positivity
  have h1 := swap_two (Finset.range (m + 1)) (Finset.range (m + 1))
    (fun ξ : Fin m ⊕ Fin ℓ → T => p ^ (m + ℓ) * nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)))
    (fun u u' ξ => if u < u' ∧ ¬(ℓ = 0 ∧ u = i ∧ u' = j) then
      gr T p m (path v (fun e => ξ (Sum.inl e)) u' - path v (fun e => ξ (Sum.inl e)) u) else 0)
    (fun u u' => 1 / ((u' - u : ℕ) : ℝ) +
        1 / ((if u < u' then j - i + ℓ - (u' - u) else 0 : ℕ) : ℝ) +
        1 / ((i - u : ℕ) : ℝ) + 1 / ((u' - j : ℕ) : ℝ))
    (Λ * (8 * Q ^ 2 / ((j - i + ℓ : ℕ) : ℝ) ^ 2)) (by
      intro u hu u' hu'
      by_cases h : u < u' ∧ ¬(ℓ = 0 ∧ u = i ∧ u' = j)
      · simp only [ite_eq_left h]
        exact pair_ww hT hV hQ hp hΛ hq hij hj hℓ hK v h.1 (by simp at hu'; omega) h.2
      · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
        positivity)
  have h2 := swap_two (Finset.range (m + 1)) (Finset.Ico 1 ℓ)
    (fun ξ : Fin m ⊕ Fin ℓ → T => p ^ (m + ℓ) * nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)))
    (fun u s ξ => gr T p m (path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s -
          path v (fun e => ξ (Sum.inl e)) u))
    (fun u s => 1 / ((i - u : ℕ) : ℝ) + 1 / ((u - j : ℕ) : ℝ) + 1 / ((j - u + s : ℕ) : ℝ) +
        1 / ((u - i + (ℓ - s) : ℕ) : ℝ))
    (Λ * (8 * Q ^ 2 / ((j - i + ℓ : ℕ) : ℝ) ^ 2)) (by
      intro u hu s hs
      exact pair_wz hT hV hQ hp hΛ hq hij hj hℓ hK v (by simp at hu; omega) hs)
  have h3 := swap_two (Finset.Ico 1 ℓ) (Finset.Ico 1 ℓ)
    (fun ξ : Fin m ⊕ Fin ℓ → T => p ^ (m + ℓ) * nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)))
    (fun s s' ξ => if s < s' then
      gr T p m (path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s' -
          path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) s) else 0)
    (fun s s' => 1 / ((s' - s : ℕ) : ℝ) +
          1 / ((if s < s' then j - i + ℓ - (s' - s) else 0 : ℕ) : ℝ))
    (Λ * (8 * Q ^ 2 / ((j - i + ℓ : ℕ) : ℝ) ^ 2)) (by
      intro s hs s' hs'
      by_cases h : s < s'
      · simp only [ite_eq_left h]
        have := pair_zz hT hV hQ hp hΛ hq hij hj hℓ hK v hs hs' h
        simpa only [ite_eq_left h] using this
      · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
        positivity)
  have h4 := mul_le_mul_of_nonneg_left (pairs_le m i j ℓ hij hj hℓ) hc0
  rw [mul_add, mul_add] at h4
  refine le_trans (le_of_eq ?_) (le_trans (add_le_add (add_le_add h1 h2) h3) h4)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [pen]
  ring

private theorem swt_sum {m i j ℓ : ℕ} (hij : i < j) (hj : j ≤ m) (hℓ : ℓ < j - i) (hK : 3 * m ≤ K)
    (h1p : 1 ≤ p * T.card) (v : A) :
    nWalk T (j - i + ℓ) 0 / (T.card : ℝ) ^ (j - i + ℓ) -
        Λ * (8 * Q ^ 2 / ((j - i + ℓ : ℕ) : ℝ) ^ 2) * (20 * ((m + 1 : ℕ) * harm (2 * m))) ≤
      ∑ γ : Fin m → T, ∑ ζ : Fin ℓ → T, p ^ m * swt T p m (path v γ) ⟨(i, j, ℓ), ζ⟩ := by
  have hV' : (0 : ℝ) < T.card := by exact_mod_cast hV
  have hpen := pen_sum hT hV hQ hp hΛ hq hij hj hℓ hK v
  have hcomb : ∑ γ : Fin m → T, ∑ ζ : Fin ℓ → T, p ^ m * swt T p m (path v γ) ⟨(i, j, ℓ), ζ⟩ =
      ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) * nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)) *
        (1 - 2 * pen T p m i j ℓ (path v (fun e => ξ (Sum.inl e)))
          (path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)))) := by
    rw [← Fintype.sum_prod_type' (f := fun (γ : Fin m → T) (ζ : Fin ℓ → T) =>
      p ^ m * swt T p m (path v γ) ⟨(i, j, ℓ), ζ⟩),
      ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin m) (Fin ℓ) T)]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hcl : path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)) ℓ =
        path v (fun e => ξ (Sum.inl e)) i ↔ stepSum ξ (dbl m ℓ i j 0 ℓ) = 0 := by
      rw [stepSum_dbl, ← path_sub v _ hij.le, path, ← sub_eq_zero]
      constructor
      · intro h; rw [← h]; abel
      · intro h; rw [← h]; abel
    change p ^ m * swt T p m (path v (fun e => ξ (Sum.inl e)))
      ⟨(i, j, ℓ), fun e => ξ (Sum.inr e)⟩ = _
    rw [swt]
    simp only [hcl, nWalk]
    split_ifs
    · rw [pow_add]; ring
    · ring
  have hmain : ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) *
      nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)) =
      (p * T.card) ^ (m + ℓ) * (nWalk T (j - i + ℓ) 0 / (T.card : ℝ) ^ (j - i + ℓ)) := by
    have h := block_sum T (dbl m ℓ i j 0 ℓ) 0 (fun _ => 1) (fun _ => 0) (by simp) (by simp)
    have hc : (dbl m ℓ i j 0 ℓ).card = j - i + ℓ := by rw [dbl_card hj le_rfl]; omega
    simp only [one_mul, zero_add, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h
    rw [← Finset.mul_sum, mul_pow, mul_assoc]
    congr 1
    rw [mul_div_assoc', eq_div_iff (by positivity), mul_comm, h]
  have hnn : 0 ≤ nWalk T (j - i + ℓ) 0 / (T.card : ℝ) ^ (j - i + ℓ) :=
    div_nonneg (nWalk_nonneg _ _ _) (by positivity)
  have h1 : nWalk T (j - i + ℓ) 0 / (T.card : ℝ) ^ (j - i + ℓ) ≤
      (p * T.card) ^ (m + ℓ) * (nWalk T (j - i + ℓ) 0 / (T.card : ℝ) ^ (j - i + ℓ)) :=
    le_mul_of_one_le_left hnn (one_le_pow₀ h1p)
  rw [hcomb]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hmain]
  have h2 : ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) * nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)) *
        (2 * pen T p m i j ℓ (path v (fun e => ξ (Sum.inl e)))
          (path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e)))) =
      2 * ∑ ξ : Fin m ⊕ Fin ℓ → T, p ^ (m + ℓ) *
        nWalk T 0 (stepSum ξ (dbl m ℓ i j 0 ℓ)) *
        pen T p m i j ℓ (path v (fun e => ξ (Sum.inl e)))
          (path (path v (fun e => ξ (Sum.inl e)) j) (fun e => ξ (Sum.inr e))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  rw [h2]
  linarith

/-- The mean number of open walks without shortcut is bounded above by `(p * |T|)^m` minus the
weighted shortcut return sum plus the second-order error term. -/
private theorem geo_sum [Countable A] {μ : Measure (Sym2 A → Bool)} [IsProbabilityMeasure μ]
    (hμ : ∀ H, μ.real {η | Opn η H} = p ^ H.card) {m : ℕ} (hK : 3 * m ≤ K)
    (h1p : 1 ≤ p * T.card) (v : A) :
    ∑ γ : Fin m → T, μ.real {η | Geo T η m (path v γ)} ≤ (p * T.card) ^ m -
      ∑ t ∈ Tri m, nWalk T (t.2.1 - t.1 + t.2.2) 0 / (T.card : ℝ) ^ (t.2.1 - t.1 + t.2.2) +
      160 * Λ * Q ^ 2 * ((m + 1 : ℕ) * harm (2 * m)) ^ 2 := by
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) (hΛ 0 (Nat.zero_le _))
  have hh := harm_nonneg (2 * m)
  calc _ ≤ ∑ γ : Fin m → T, (p ^ m - ∑ t ∈ Tri m, ∑ ζ : Fin t.2.2 → T,
        p ^ m * swt T p m (path v γ) ⟨t, ζ⟩) := by
        refine Finset.sum_le_sum fun γ _ => (geo_prob hT hp hμ (path v γ)).trans (le_of_eq ?_)
        rw [mul_sub, mul_one, Finset.sum_sigma, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
    _ = (p * T.card) ^ m - ∑ t ∈ Tri m, ∑ γ : Fin m → T, ∑ ζ : Fin t.2.2 → T,
        p ^ m * swt T p m (path v γ) ⟨t, ζ⟩ := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm]
        simp [mul_pow, mul_comm]
    _ ≤ (p * T.card) ^ m - ∑ t ∈ Tri m, (nWalk T (t.2.1 - t.1 + t.2.2) 0 /
          (T.card : ℝ) ^ (t.2.1 - t.1 + t.2.2) - (160 * Λ * Q ^ 2 * ((m + 1 : ℕ) * harm (2 * m))) *
          (1 / ((t.2.1 - t.1 + t.2.2 : ℕ) : ℝ) ^ 2)) := by
        refine sub_le_sub_left (Finset.sum_le_sum fun t ht => ?_) _
        obtain ⟨h1, h2, h3⟩ := mem_Tri.mp ht
        refine le_trans (le_of_eq ?_) (swt_sum hT hV hQ hp hΛ hq h1 h2 h3 hK h1p v)
        ring
    _ ≤ _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (tri_inv_sq m)
          (by positivity : 0 ≤ 160 * Λ * Q ^ 2 * ((m + 1 : ℕ) * harm (2 * m)))
        have e : 160 * Λ * Q ^ 2 * ((m + 1 : ℕ) * harm (2 * m)) * ((m + 1 : ℕ) * harm (2 * m)) =
          160 * Λ * Q ^ 2 * ((m + 1 : ℕ) * harm (2 * m)) ^ 2 := by ring
        rw [e] at this
        linarith
end Main

section One

private theorem seg1_sum_sq (R : ℕ) :
    ∑ a ∈ seg1 R, (a : ℝ) ^ 2 = (R : ℝ) * (R + 1) * (2 * R + 1) / 3 := by
  induction R with
  | zero => simp [seg1]
  | succ R ih =>
    have h : seg1 (R + 1) = insert (-((R : ℤ) + 1)) (insert ((R : ℤ) + 1) (seg1 R)) := by
      ext t; simp only [seg1, Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [h, Finset.sum_insert, Finset.sum_insert, ih]
    · push_cast; ring
    · simp [seg1]
    · simp only [seg1, Finset.mem_insert, Finset.mem_Icc]; omega

private theorem seg1_sum_id (R : ℕ) : ∑ a ∈ seg1 R, (a : ℝ) = 0 := by
  have h := sum_symm (seg1_symm R) (fun a : ℤ => (a : ℝ))
  simp only [Int.cast_neg, Finset.sum_neg_distrib] at h
  linarith

/-- Berry–Esseen bound for the counts of one-dimensional walks. -/
private theorem count_be : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → ∀ n : ℕ, 1 ≤ n → ∀ a b : ℤ, a ≤ b →
    |(∑ z ∈ Finset.Ioc a b, nWalk (seg1 R) n z) / (2 * R + 1 : ℝ) ^ n -
      ((gaussianReal 0 1).real (Set.Iic (b / Real.sqrt (n * (R * (R + 1) / 3)))) -
        (gaussianReal 0 1).real (Set.Iic (a / Real.sqrt (n * (R * (R + 1) / 3)))))| ≤
      C / Real.sqrt n := by
  obtain ⟨C, hC, hbe⟩ := MathlibExt.Probability.BerryEsseenWanted.berry_esseen
  refine ⟨4 * C, by positivity, fun R hR n hn a b hab => ?_⟩
  have hSne : (seg1 R).Nonempty := ⟨0, by simp [seg1]⟩
  obtain ⟨P, hP, X, hXm, hXi, hXid, hXu⟩ := exists_steps (seg1 R) hSne
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hcard : ((seg1 R).card : ℝ) = 2 * R + 1 := by rw [seg1_card]; push_cast; ring
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := Measurable.of_discrete
  let Z : ℕ → (ℕ → ℤ) → ℝ := fun j ω => (X j ω : ℝ)
  have hZm : ∀ j, Measurable (Z j) := fun j => hcast.comp (hXm j)
  have hZi : iIndepFun Z P := hXi.comp (fun _ z => (z : ℝ)) fun _ => hcast
  have hZid : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i => (hXid i).comp hcast
  have hbdd : ∀ᵐ ω ∂P, ‖Z 0 ω‖ ≤ R := by
    filter_upwards [ae_mem hSne hXm hXu 0] with ω hω
    simp only [seg1, Finset.mem_Icc] at hω
    change ‖((X 0 ω : ℤ) : ℝ)‖ ≤ R
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by exact_mod_cast hω.1, by exact_mod_cast hω.2⟩
  have hL3 : MemLp (Z 0) 3 P := MemLp.of_bound (hZm 0).aestronglyMeasurable R hbdd
  have hL1 : Integrable (Z 0) P := hL3.integrable (by norm_num)
  have hmean : ∫ ω, Z 0 ω ∂P = 0 := by
    have := integral_law hSne hXm hXu 0 (fun z : ℤ => (z : ℝ))
    rw [seg1_sum_id, zero_div] at this
    exact this
  have hvar : Var[Z 0; P] = R * (R + 1) / 3 := by
    rw [variance_of_integral_eq_zero (hZm 0).aemeasurable hmean]
    have := integral_law hSne hXm hXu 0 (fun z : ℤ => (z : ℝ) ^ 2)
    rw [seg1_sum_sq, hcard] at this
    refine this.trans ?_
    field_simp
  have hthird : ∫ ω, |Z 0 ω| ^ 3 ∂P ≤ R * (R * (R + 1) / 3) := by
    have h1 := integral_law hSne hXm hXu 0 (fun z : ℤ => |(z : ℝ)| ^ 3)
    have h2 : ∑ a ∈ seg1 R, |(a : ℝ)| ^ 3 ≤ R * ∑ a ∈ seg1 R, (a : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have h3 : |(a : ℝ)| ≤ R := by
        simp only [seg1, Finset.mem_Icc] at ha
        rw [abs_le]
        exact ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
      calc |(a : ℝ)| ^ 3 = |(a : ℝ)| * (a : ℝ) ^ 2 := by rw [← sq_abs (a : ℝ)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    rw [seg1_sum_sq] at h2
    refine h1.le.trans ?_
    rw [hcard, div_le_iff₀ (by positivity)]
    refine h2.trans (le_of_eq ?_)
    ring
  set V : ℝ := R * (R + 1) / 3 with hV
  have hVpos : 0 < V := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := Real.sqrt (n * V) with hc
  have hcpos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have herr : ∀ x : ℝ, |(P.map (fun ω => (∑ i ∈ Finset.range n, Z i ω) / c)).real (Set.Iic x) -
      (gaussianReal 0 1).real (Set.Iic x)| ≤ 2 * C / Real.sqrt n := by
    intro x
    have h := hbe Z hZm hZi hZid hL1 hL3 hmean (by rw [hvar]; exact hVpos) n hn x
    rw [hvar] at h
    refine h.trans ?_
    have hsV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hVpos
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
    have h1 : (R : ℝ) ≤ 2 * Real.sqrt V := by
      have : (R : ℝ) / 2 ≤ Real.sqrt V := Real.le_sqrt_of_sq_le (by rw [hV]; nlinarith)
      linarith
    have h2 : Real.sqrt V ^ 2 = V := Real.sq_sqrt hVpos.le
    rw [div_le_div_iff₀ (by positivity) hsn]
    have h3 : (∫ ω, |Z 0 ω| ^ 3 ∂P) ≤ 2 * Real.sqrt V ^ 3 := by
      refine hthird.trans ?_
      calc (R : ℝ) * V ≤ 2 * Real.sqrt V * V := mul_le_mul_of_nonneg_right h1 hVpos.le
        _ = 2 * Real.sqrt V ^ 3 := by rw [pow_succ, h2]; ring
    calc C * (∫ ω, |Z 0 ω| ^ 3 ∂P) * Real.sqrt n ≤ C * (2 * Real.sqrt V ^ 3) * Real.sqrt n := by
          gcongr
      _ = _ := by ring
  have hcdf : ∀ y : ℤ, (P.map (fun ω => (∑ i ∈ Finset.range n, Z i ω) / c)).real
      (Set.Iic ((y : ℝ) / c)) = P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ y} := by
    intro y
    have hm : Measurable (fun ω => (∑ i ∈ Finset.range n, Z i ω) / c) :=
      (Finset.measurable_sum _ fun j _ => hZm j).div_const c
    rw [map_measureReal_apply hm measurableSet_Iic]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Z]
    rw [div_le_div_iff_of_pos_right hcpos]
    exact_mod_cast Iff.rfl
  have hSm : Measurable fun ω => ∑ i ∈ Finset.range n, X i ω :=
    Finset.measurable_sum _ fun j _ => hXm j
  have hsum : (∑ z ∈ Finset.Ioc a b, nWalk (seg1 R) n z) / (2 * R + 1 : ℝ) ^ n =
      P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ b} -
        P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ a} := by
    have h1 : ∀ z : ℤ, nWalk (seg1 R) n z / (2 * R + 1 : ℝ) ^ n =
        P.real ((fun ω => ∑ i ∈ Finset.range n, X i ω) ⁻¹' {z}) := by
      intro z
      rw [← nWalk_neg (seg1_symm R), ← hcard, ← sum_law hSne hXm hXi hXu n (-z)]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      omega
    rw [Finset.sum_div, Finset.sum_congr rfl fun z _ => h1 z, ← measureReal_biUnion_finset]
    · rw [← measureReal_sdiff]
      · congr 1
        ext ω
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_Ioc,
          exists_prop, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨z, h, rfl⟩; omega
        · intro h; exact ⟨_, by omega, rfl⟩
      · intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        omega
      · exact hSm (measurableSet_Iic (a := a))
    · intro x _ y _ hxy
      exact Disjoint.preimage _ (by simpa using hxy)
    · intro z _; exact hSm (measurableSet_singleton z)
  have h1 := herr (b / c)
  have h2 := herr (a / c)
  rw [hcdf] at h1 h2
  rw [hsum]
  rw [abs_le] at h1 h2 ⊢
  have e : 4 * C / Real.sqrt n = 2 * C / Real.sqrt n + 2 * C / Real.sqrt n := by ring
  rw [e]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem gauss_window {x y : ℝ} (hxy : x ≤ y) :
    (gaussianReal 0 1).real (Set.Iic y) - (gaussianReal 0 1).real (Set.Iic x) =
      ∫ t in x..y, gaussianPDFReal 0 1 t := by
  have h1 : (gaussianReal 0 1).real (Set.Ioc x y) =
      (gaussianReal 0 1).real (Set.Iic y) - (gaussianReal 0 1).real (Set.Iic x) := by
    rw [← measureReal_sdiff (Set.Iic_subset_Iic.mpr hxy) measurableSet_Iic]
    congr 1
    ext t; simp [and_comm]
  rw [← h1, intervalIntegral.integral_of_le hxy, measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ =>
      gaussianPDFReal_nonneg _ _ _)]

private theorem gauss_upper {x y : ℝ} (hxy : x ≤ y) :
    (gaussianReal 0 1).real (Set.Iic y) - (gaussianReal 0 1).real (Set.Iic x) ≤ y - x := by
  rw [gauss_window hxy]
  have h : ∀ t : ℝ, gaussianPDFReal 0 1 t ≤ 1 := by
    intro t
    rw [gaussianPDFReal]
    have h1 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_)
      have := Real.pi_gt_three
      push_cast; linarith
    have h2 : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
      rw [neg_div]; linarith
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have := intervalIntegral.integral_mono_on hxy
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable)
    (intervalIntegrable_const (c := (1 : ℝ))) fun t _ => h t
  simpa using this

private theorem gauss_lower {x y M : ℝ} (hxy : x ≤ y) (hx : -M ≤ x) (hy : y ≤ M) :
    (y - x) * ((√(2 * Real.pi))⁻¹ * (1 - M ^ 2 / 2)) ≤
      (gaussianReal 0 1).real (Set.Iic y) - (gaussianReal 0 1).real (Set.Iic x) := by
  rw [gauss_window hxy]
  have h : ∀ t ∈ Set.Icc x y, (√(2 * Real.pi))⁻¹ * (1 - M ^ 2 / 2) ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    rw [gaussianPDFReal]
    have h0 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ = (√(2 * Real.pi))⁻¹ := by simp
    rw [h0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := Real.add_one_le_exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))
    refine le_trans ?_ h1
    have h2 : t ^ 2 ≤ M ^ 2 := by
      refine sq_le_sq' (by linarith [ht.1]) (by linarith [ht.2])
    push_cast
    linarith
  have := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c := (√(2 * Real.pi))⁻¹ * (1 - M ^ 2 / 2)))
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  exact this
end One

section Two

private theorem count_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ n : ℕ, 1 ≤ n → ∀ x : ℤ,
    nWalk (seg1 R) n x ≤ (2 * R + 1 : ℝ) ^ n * (C / (Real.sqrt n * (2 * R + 1))) := by
  obtain ⟨C, hC, h⟩ := count_be
  refine ⟨2 * (4 + C), by linarith, fun R hR n hn x => (nWalk_le_zero R n x).trans ?_⟩
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hsn : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have e : (2 * R + 1 : ℝ) ^ (k + 1) * (2 * (4 + C) / (Real.sqrt ((k + 1 : ℕ) : ℝ) * (2 * R + 1))) =
      (2 * R + 1 : ℝ) ^ k * (2 * (4 + C) / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    rw [pow_succ]; field_simp
  rw [e]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (nWalk_succ_le_card _ _ _).trans ?_
    simp only [pow_zero, zero_add, Nat.cast_one, Real.sqrt_one]
    linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := h R hR k hk (-(R : ℤ) - 1) R (by omega)
  have h2 : nWalk (seg1 R) (k + 1) 0 = ∑ z ∈ Finset.Ioc (-(R : ℤ) - 1) R, nWalk (seg1 R) k z := by
    simp only [nWalk, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z; simp only [seg1, Finset.mem_Icc, Finset.mem_Ioc]; omega
  set c : ℝ := Real.sqrt (k * (R * (R + 1) / 3)) with hc
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hcl : Real.sqrt k * ((2 * R + 1) / 4) ≤ c := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hcl
  have h3 := gauss_upper (x := ((-(R : ℤ) - 1 : ℤ) : ℝ) / c) (y := ((R : ℤ) : ℝ) / c) (by
    gcongr; exact_mod_cast (by omega : -(R : ℤ) - 1 ≤ R))
  have h4 : ((R : ℤ) : ℝ) / c - ((-(R : ℤ) - 1 : ℤ) : ℝ) / c ≤ 4 / Real.sqrt k := by
    rw [← sub_div, div_le_div_iff₀ hcpos hsk]
    push_cast
    linarith
  have h5 := (abs_le.mp h1).2
  have h6 : (∑ z ∈ Finset.Ioc (-(R : ℤ) - 1) R, nWalk (seg1 R) k z) / (2 * R + 1 : ℝ) ^ k ≤
      (4 + C) / Real.sqrt k := by
    rw [add_div]; linarith
  have h7 : (4 + C) / Real.sqrt k ≤ 2 * (4 + C) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    have h8 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt k := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
      push_cast; linarith
    rw [div_le_div_iff₀ hsk hsn]
    calc (4 + C) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (4 + C) * (2 * Real.sqrt k) := by gcongr
      _ = _ := by ring
  rw [h2]
  rw [div_le_iff₀ (by positivity)] at h6
  refine h6.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h7 (by positivity)

private theorem count_lower (η : ℝ) (h0 : 0 < η) (h1 : η < 1) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ R : ℕ, 1 ≤ R → ∀ n : ℕ, n₀ ≤ n →
      (1 - η) * ((√(2 * Real.pi))⁻¹ / √(n * (R * (R + 1) / 3))) ≤
        nWalk (seg1 R) n 0 / (2 * R + 1 : ℝ) ^ n := by
  obtain ⟨C, hC, h⟩ := count_be
  set B : ℝ := 8 / η + 24 * C / η ^ 2 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨⌈B ^ 2⌉₊ + 1, by omega, fun R hR n hn => ?_⟩
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hn1 : 1 ≤ n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnB : B ≤ √n := by
    refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast (by omega : ⌈B ^ 2⌉₊ ≤ n)
  have hsn : 0 < √(n : ℝ) := lt_of_lt_of_le hB0 hnB
  set c : ℝ := √(n * (R * (R + 1) / 3)) with hc
  have hcl : √(n : ℝ) / 2 ≤ c := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by nlinarith : (0 : ℝ) ≤ R * (R + 1) - 1)]
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hcl
  set κ : ℝ := (√(2 * Real.pi))⁻¹ with hκ
  have hκ1 : 1 / 3 ≤ κ := by
    rw [hκ, one_div]
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_four]
  set a : ℝ := η / 4 with ha
  have ha0 : 0 < a := by positivity
  have hac : 1 ≤ a * c := by
    have h2 : 8 / η ≤ √(n : ℝ) :=
      le_trans (by rw [hB]; linarith [show 0 < 24 * C / η ^ 2 by positivity]) hnB
    rw [div_le_iff₀ h0] at h2
    rw [ha]; nlinarith
  have herr : C / √(n : ℝ) ≤ κ * (η / 2) * a := by
    have h2 : 24 * C / η ^ 2 ≤ √(n : ℝ) :=
      le_trans (by rw [hB]; linarith [show 0 < 8 / η by positivity]) hnB
    rw [div_le_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ hsn, ha]
    have h3 : 1 / 3 * (√(n : ℝ) * η ^ 2) ≤ κ * (√(n : ℝ) * η ^ 2) :=
      mul_le_mul_of_nonneg_right hκ1 (by positivity)
    nlinarith
  set t : ℕ := ⌊a * c⌋₊ with ht
  have ht1 : (t : ℝ) ≤ a * c := Nat.floor_le (by positivity)
  have ht2 : a * c < t + 1 := Nat.lt_floor_add_one _
  have hM : ((t : ℝ) + 1) / c ≤ η / 2 := by
    rw [div_le_iff₀ hcpos]
    have : a * c = η / 4 * c := by rw [ha]
    linarith
  have h2 := (abs_le.mp (h R hR n hn1 (-(t : ℤ) - 1) t (by omega))).1
  have h3 := gauss_lower (x := ((-(t : ℤ) - 1 : ℤ) : ℝ) / c) (y := ((t : ℤ) : ℝ) / c)
    (M := η / 2) (by gcongr; exact_mod_cast (by omega : -(t : ℤ) - 1 ≤ t))
    (by push_cast; rw [show (-(t : ℝ) - 1) / c = -((t + 1) / c) by ring]; linarith)
    (by push_cast; refine le_trans ?_ hM; gcongr; linarith)
  have h4 : ∑ z ∈ Finset.Ioc (-(t : ℤ) - 1) t, nWalk (seg1 R) n z ≤
      (2 * t + 1) * nWalk (seg1 R) n 0 := by
    refine (Finset.sum_le_sum fun z _ => nWalk_le_zero R n z).trans (le_of_eq ?_)
    rw [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
    congr 1
    have : ((t : ℤ) - (-(t : ℤ) - 1)).toNat = 2 * t + 1 := by omega
    rw [this]; push_cast; ring
  set r : ℝ := nWalk (seg1 R) n 0 / (2 * R + 1 : ℝ) ^ n with hr
  have h5 : (∑ z ∈ Finset.Ioc (-(t : ℤ) - 1) t, nWalk (seg1 R) n z) / (2 * R + 1 : ℝ) ^ n ≤
      (2 * t + 1) * r := by
    rw [hr, mul_div_assoc']; gcongr
  have h6 : ((t : ℤ) : ℝ) / c - ((-(t : ℤ) - 1 : ℤ) : ℝ) / c = (2 * t + 1) / c := by
    push_cast; ring
  rw [h6] at h3
  have h7 : (2 * (t : ℝ) + 1) / c * (κ * (1 - (η / 2) ^ 2 / 2)) - κ * (η / 2) * a ≤
      (2 * t + 1) * r := by linarith
  have h8 : κ * (η / 2) * a ≤ (2 * (t : ℝ) + 1) / c * (κ * (η / 2)) := by
    have : a ≤ (2 * (t : ℝ) + 1) / c := by
      rw [le_div_iff₀ hcpos]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have h9 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ κ * (η / 2))
    linarith
  have h9 : (2 * (t : ℝ) + 1) * ((1 - η) * (κ / c)) ≤ (2 * t + 1) * r := by
    refine le_trans ?_ h7
    have h10 : (2 * (t : ℝ) + 1) * ((1 - η) * (κ / c)) =
      (2 * (t : ℝ) + 1) / c * (κ * (1 - η)) := by ring
    rw [h10]
    have h11 : (2 * (t : ℝ) + 1) / c * (κ * (1 - η)) ≤
        (2 * (t : ℝ) + 1) / c * (κ * (1 - (η / 2) ^ 2 / 2 - η / 2)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      nlinarith
    calc _ ≤ _ := h11
      _ = (2 * (t : ℝ) + 1) / c * (κ * (1 - (η / 2) ^ 2 / 2)) -
          (2 * (t : ℝ) + 1) / c * (κ * (η / 2)) := by ring
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left h9 (by positivity)
end Two

section Cube
private theorem cube_upper (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ n : ℕ, 1 ≤ n →
    ∀ x : Fin d → ℤ, nWalk (cube d R) n x ≤
      ((cube d R).card : ℝ) ^ n * (C / (Real.sqrt n ^ d * (cube d R).card)) := by
  obtain ⟨C, hC, h⟩ := count_upper
  refine ⟨C ^ d, one_le_pow₀ hC, fun R hR n hn x => ?_⟩
  rw [nWalk_cube]
  have hn' : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  calc ∏ c, nWalk (seg1 R) n (x c)
      ≤ ∏ _c : Fin d, (2 * R + 1 : ℝ) ^ n * (C / (Real.sqrt n * (2 * R + 1))) :=
        Finset.prod_le_prod₀ (fun c _ => nWalk_nonneg _ _ _) fun c _ => h R hR n hn (x c)
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, cube_card]
        push_cast
        rw [mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n d]
end Cube

section Cont
open WantedExt.Biology.RangeRSIRCriticalProbabilityWanted
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → (Fin d → ℝ)}

private theorem vol_cube : (volume (Set.Icc (-1 : Fin d → ℝ) 1)) = 2 ^ d := by
  rw [Real.volume_Icc_pi]
  simp only [Pi.neg_apply, Pi.one_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private theorem round_iff (y : ℝ) (a : ℤ) (h : ℝ) (hh : 0 < h) :
    round (h * y) = a ↔ y ∈ Set.Ico ((a - 1 / 2) / h) ((a + 1 / 2) / h) := by
  rw [round_eq, Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ hh, lt_div_iff₀ hh]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit [IsProbabilityMeasure P] in
/-- Rounded uniform vectors are uniform on the integer cube. -/
private theorem round_law (hu : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume)
    (R j : ℕ) (a : Fin d → ℤ) (ha : a ∈ cube d R) :
    P.real ((fun ω c => round (((R : ℝ) + 1 / 2) * Y j ω c)) ⁻¹' {a}) =
      ((cube d R).card : ℝ)⁻¹ := by
  have hh : (0 : ℝ) < (R : ℝ) + 1 / 2 := by positivity
  have h1 : ((fun ω c => round (((R : ℝ) + 1 / 2) * Y j ω c)) ⁻¹' {a}) =
      Y j ⁻¹' (Set.univ.pi fun c => Set.Ico ((a c - 1 / 2) / ((R : ℝ) + 1 / 2))
        ((a c + 1 / 2) / ((R : ℝ) + 1 / 2))) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_univ_pi,
      round_iff _ _ _ hh]
  have hsub : (Set.univ.pi fun c => Set.Ico ((a c - 1 / 2) / ((R : ℝ) + 1 / 2))
        ((a c + 1 / 2) / ((R : ℝ) + 1 / 2))) ⊆ Set.Icc (-1 : Fin d → ℝ) 1 := by
    intro y hy
    simp only [cube, Fintype.mem_piFinset, seg1, Finset.mem_Icc] at ha
    simp only [Set.mem_univ_pi, Set.mem_Ico] at hy
    refine ⟨fun c => ?_, fun c => ?_⟩
    · have h2 : (-(R : ℝ)) ≤ a c := by exact_mod_cast (ha c).1
      refine le_trans ?_ (hy c).1
      rw [Pi.neg_apply, Pi.one_apply, le_div_iff₀ hh]; linarith
    · have h2 : (a c : ℝ) ≤ R := by exact_mod_cast (ha c).2
      refine (hy c).2.le.trans ?_
      rw [Pi.one_apply, div_le_iff₀ hh]; linarith
  have h2 := (hu j).measure_preimage
    (MeasurableSet.univ_pi fun c => measurableSet_Ico (a := (a c - 1 / 2) / ((R : ℝ) + 1 / 2))
      (b := (a c + 1 / 2) / ((R : ℝ) + 1 / 2)))
  rw [h1, measureReal_def, h2, Set.inter_eq_self_of_subset_right hsub, vol_cube,
    Real.volume_pi_Ico, cube_card]
  have h3 : ∀ c, (a c + 1 / 2) / ((R : ℝ) + 1 / 2) - (a c - 1 / 2) / ((R : ℝ) + 1 / 2) =
      1 / ((R : ℝ) + 1 / 2) := by intro c; rw [← sub_div]; congr 1; ring
  simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity)]
  push_cast
  rw [← div_pow, ← inv_pow]
  congr 1
  simp only [ENNReal.toReal_ofNat]
  field_simp

private theorem return_le_aux (hYm : ∀ j, Measurable (Y j))
    (hu : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume)
    (hi : iIndepFun Y P) (R k : ℕ) (hk : 1 ≤ k) :
    returnProbability P Y k ≤
      ((cube d R).card : ℝ) * (nWalk (cube d R) (k + 1) 0 / ((cube d R).card : ℝ) ^ (k + 1)) +
        (((cube d (R + k)).card : ℝ) - (cube d R).card) / (cube d R).card := by
  set S := cube d R with hS
  have hSne : S.Nonempty := ⟨0, zero_mem_cube d R⟩
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hg : Measurable (fun (y : Fin d → ℝ) (c : Fin d) => round (((R : ℝ) + 1 / 2) * y c)) := by
    refine measurable_pi_iff.mpr fun c => ?_
    simp only [round_eq]
    have h : Measurable fun y : Fin d → ℝ => ((R : ℝ) + 1 / 2) * y c + 1 / 2 :=
      ((measurable_pi_apply c).const_mul _).add_const _
    exact Int.measurable_floor.comp h
  let X : ℕ → Ω → (Fin d → ℤ) := fun j ω c => round (((R : ℝ) + 1 / 2) * Y j ω c)
  have hXm : ∀ j, Measurable (X j) := fun j => hg.comp (hYm j)
  have hXi : iIndepFun X P := hi.comp (fun _ y c => round (((R : ℝ) + 1 / 2) * y c)) fun _ => hg
  have hXu : ∀ j, ∀ a ∈ S, P.real (X j ⁻¹' {a}) = (S.card : ℝ)⁻¹ := fun j a ha =>
    round_law hu R j a ha
  have hSsub : S ⊆ cube d (R + k) := by
    intro x hx
    simp only [hS, cube, Fintype.mem_piFinset, seg1, Finset.mem_Icc] at hx ⊢
    intro c; have := hx c; push_cast; omega
  have hSm : Measurable fun ω => ∑ j ∈ Finset.range k, X j ω :=
    Finset.measurable_sum _ fun j _ => hXm j
  have hprob : ∀ x : Fin d → ℤ, P.real ((fun ω => ∑ j ∈ Finset.range k, X j ω) ⁻¹' {x}) =
      nWalk S k x / (S.card : ℝ) ^ k := by
    intro x
    rw [← nWalk_neg (cube_symm d R), ← sum_law hSne hXm hXi hXu k (-x)]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [neg_add_eq_zero, eq_comm]
  have hsub : {ω | (∑ j ∈ Finset.range k, Y j ω) ∈ Set.Icc (-1 : Fin d → ℝ) 1} ⊆
      ⋃ x ∈ cube d (R + k), (fun ω => ∑ j ∈ Finset.range k, X j ω) ⁻¹' {x} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop,
      exists_eq_right']
    simp only [cube, Fintype.mem_piFinset, seg1, Finset.mem_Icc]
    intro c
    have h1 := hω.1 c
    have h2 := hω.2 c
    simp only [Pi.neg_apply, Pi.one_apply, Finset.sum_apply] at h1 h2 ⊢
    have h3 : |((∑ j ∈ Finset.range k, X j ω c : ℤ) : ℝ) -
        ((R : ℝ) + 1 / 2) * ∑ j ∈ Finset.range k, Y j ω c| ≤ k * (1 / 2) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _j ∈ Finset.range k, (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_sub_comm]
            exact abs_sub_round _
        _ = _ := by simp
    rw [abs_le] at h3
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have h4 : ((R : ℝ) + 1 / 2) * ∑ j ∈ Finset.range k, Y j ω c ≤ (R : ℝ) + 1 / 2 := by nlinarith
    have h5 : -((R : ℝ) + 1 / 2) ≤ ((R : ℝ) + 1 / 2) * ∑ j ∈ Finset.range k, Y j ω c := by nlinarith
    constructor
    · have : (-((R : ℝ) + k)) ≤ ((∑ j ∈ Finset.range k, X j ω c : ℤ) : ℝ) := by linarith [h3.1]
      exact_mod_cast this
    · have : ((∑ j ∈ Finset.range k, X j ω c : ℤ) : ℝ) ≤ (R : ℝ) + k := by linarith [h3.2]
      exact_mod_cast this
  have h1 : returnProbability P Y k ≤ ∑ x ∈ cube d (R + k), nWalk S k x / (S.card : ℝ) ^ k := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun x _ => hprob x
  refine h1.trans ?_
  rw [← Finset.sum_sdiff hSsub, add_comm]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [← Finset.sum_div, nWalk]
    simp only [zero_add]
    rw [pow_succ]
    field_simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    calc _ ≤ ∑ _x ∈ cube d (R + (k' + 1)) \ S, (S.card : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [div_le_iff₀ (by positivity), pow_succ]
          refine (nWalk_succ_le_card _ _ _).trans (le_of_eq ?_)
          field_simp
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hSsub,
            Nat.cast_sub (Finset.card_le_card hSsub), div_eq_mul_inv]

private theorem return_le (hu : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume)
    (hi : iIndepFun Y P) (R k : ℕ) (hk : 1 ≤ k) :
    returnProbability P Y k ≤
      ((cube d R).card : ℝ) * (nWalk (cube d R) (k + 1) 0 / ((cube d R).card : ℝ) ^ (k + 1)) +
        (((cube d (R + k)).card : ℝ) - (cube d R).card) / (cube d R).card := by
  have hae : ∀ j, AEMeasurable (Y j) P := fun j =>
    (hu j).aemeasurable
  have heq : ∀ j, Y j =ᵐ[P] (hae j).mk (Y j) := fun j => (hae j).ae_eq_mk
  have h := return_le_aux (P := P) (Y := fun j => (hae j).mk (Y j))
    (fun j => (hae j).measurable_mk)
    (fun j => (hu j).congr (heq j).symm)
    (hi.congr heq) R k hk
  refine le_trans (le_of_eq ?_) h
  refine measureReal_congr ?_
  have h1 : ∀ᵐ ω ∂P, ∀ j, Y j ω = (hae j).mk (Y j) ω := ae_all_iff.mpr heq
  filter_upwards [h1] with ω hω
  simp only [hω]
end Cont

section Bridge
open WantedExt.Biology.RangeRSIRCriticalProbabilityWanted
open MathlibExt.Probability.ProductBondPercolation

private theorem opn_prob {A : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (H : Finset (Sym2 A)) : (gbernoulliLaw (V := A) p hp0 hp1).real {η | Opn η H} = p ^ H.card := by
  have h1 : {η : Sym2 A → Bool | Opn η H} = Set.pi (H : Set (Sym2 A)) fun _ => {true} := by
    ext η; simp [Opn, Set.mem_pi]
  have h2 : (bernoulliMeasure true false ⟨p, hp0, hp1⟩).real {true} = p :=
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (by simp) (by simp)
  rw [h1, gbernoulliLaw, measureReal_def,
    Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton true, Finset.prod_const,
    ENNReal.toReal_pow, ← measureReal_def, h2]

private theorem gcluster_subset {A : Type*} (G : SimpleGraph A) (ω : Sym2 A → Bool) (x : A) :
    gcluster G ω x ⊆ clus G ω x := by
  rintro y ⟨w⟩
  have h : ∀ {a b : A} (_ : (openSubgraph G ω).Walk a b), a ∈ clus G ω x → b ∈ clus G ω x := by
    intro a b w
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      intro ha
      simp only [openSubgraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_ofPred_eq] at hadj
      exact ih (clus_step ha hadj.2 hadj.1.1)
  exact h w mem_clus_self

/-- steps of the range-`R` graph -/
private def stp (d R : ℕ) : Finset (Fin d → ℤ) := (cube d R).erase 0

private theorem stp_card (d R : ℕ) : (stp d R).card + 1 = (cube d R).card :=
  Finset.card_erase_add_one (zero_mem_cube d R)

private theorem stp_symm (d R : ℕ) : ∀ s ∈ stp d R, -s ∈ stp d R := by
  intro s hs
  rw [stp, Finset.mem_erase] at hs ⊢
  exact ⟨neg_ne_zero.mpr hs.1, cube_symm d R s hs.2⟩

private theorem adj_iff (d R : ℕ) (x y : Fin d → ℤ) :
    (rangeGraph d R).Adj x y ↔ y - x ∈ stp d R := by
  change (x ≠ y ∧ ∀ i, |x i - y i| ≤ (R : ℤ)) ↔ _
  rw [stp, Finset.mem_erase, sub_ne_zero, ne_comm]
  refine and_congr_right fun _ => ?_
  simp only [cube, Fintype.mem_piFinset, seg1, Finset.mem_Icc, Pi.sub_apply]
  refine forall_congr' fun i => ?_
  rw [abs_le]; omega

/-- weighted return probabilities of the lazy walk -/
private noncomputable def bq (d R N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 N, (((k + 1) / 2 : ℕ) : ℝ) *
    (nWalk (cube d R) k 0 / ((cube d R).card : ℝ) ^ k)

variable {d : ℕ} (hd : 4 ≤ d) {C : ℝ} (hC : 1 ≤ C) {R : ℕ}
  (hub : ∀ n : ℕ, 1 ≤ n → ∀ x : Fin d → ℤ, nWalk (cube d R) n x ≤
      ((cube d R).card : ℝ) ^ n * (C / (Real.sqrt n ^ d * (cube d R).card)))
include hd hC hub

private theorem hub_sq {n : ℕ} (hn : 1 ≤ n) (x : Fin d → ℤ) : nWalk (cube d R) n x ≤
    ((cube d R).card : ℝ) ^ n * (C / ((n : ℝ) ^ 2 * (cube d R).card)) := by
  have hQ : (0 : ℝ) < (cube d R).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_cube d R⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (hub n hn x).trans ?_
  have h1 : (n : ℝ) ^ 2 ≤ Real.sqrt n ^ d := by
    calc (n : ℝ) ^ 2 = Real.sqrt n ^ 4 := by
          rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
      _ ≤ _ := pow_le_pow_right₀ (Real.one_le_sqrt.mpr hn') hd
  gcongr

private theorem stp_upper {n : ℕ} (hn : 1 ≤ n) (hnV : n ≤ (stp d R).card) (x : Fin d → ℤ) :
    nWalk (stp d R) n x ≤ ((stp d R).card : ℝ) ^ n * (3 * C / (cube d R).card / (n : ℝ) ^ 2) := by
  have hV : (0 : ℝ) < (stp d R).card := by exact_mod_cast (by omega : 0 < (stp d R).card)
  have hQV : ((cube d R).card : ℝ) = (stp d R).card + 1 := by exact_mod_cast (stp_card d R).symm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((cube d R).card : ℝ) ^ n ≤ ((stp d R).card : ℝ) ^ n * 3 := by
    have h2 : ((cube d R).card : ℝ) ≤ (stp d R).card * Real.exp (1 / (stp d R).card) := by
      have := Real.add_one_le_exp (1 / ((stp d R).card : ℝ))
      calc ((cube d R).card : ℝ) = (stp d R).card * (1 / (stp d R).card + 1) := by
            rw [hQV]; field_simp; ring
        _ ≤ _ := by gcongr
    calc _ ≤ ((stp d R).card * Real.exp (1 / (stp d R).card)) ^ n := by gcongr
      _ = ((stp d R).card : ℝ) ^ n * Real.exp (n * (1 / (stp d R).card)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h3 : (n : ℝ) * (1 / (stp d R).card) ≤ 1 := by
            rw [mul_one_div, div_le_one hV]; exact_mod_cast hnV
          have := Real.exp_one_lt_d9
          linarith [Real.exp_le_exp.mpr h3]
  refine (nWalk_mono (Finset.erase_subset _ _) n x).trans
    ((hub_sq hd hC hub hn x).trans ?_)
  have hQ : (0 : ℝ) < (cube d R).card := by rw [hQV]; positivity
  calc _ ≤ ((stp d R).card : ℝ) ^ n * 3 * (C / ((n : ℝ) ^ 2 * (cube d R).card)) := by gcongr
    _ = _ := by field_simp

private theorem stp_lower (N : ℕ) (hV : 0 < (stp d R).card) :
    bq d R N - 3 * C * N / ((cube d R).card : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 N, (((k + 1) / 2 : ℕ) : ℝ) *
        (nWalk (stp d R) k 0 / ((stp d R).card : ℝ) ^ k) := by
  have hV' : (0 : ℝ) < (stp d R).card := by exact_mod_cast hV
  have hQV : ((cube d R).card : ℝ) = (stp d R).card + 1 := by exact_mod_cast (stp_card d R).symm
  have hQ : (0 : ℝ) < (cube d R).card := by rw [hQV]; positivity
  have hsub : ∑ k ∈ Finset.Icc 2 N, (((k + 1) / 2 : ℕ) : ℝ) *
        (nWalk (stp d R) k 0 / ((stp d R).card : ℝ) ^ k) ≤ ∑ k ∈ Finset.Icc 1 N,
        (((k + 1) / 2 : ℕ) : ℝ) * (nWalk (stp d R) k 0 / ((stp d R).card : ℝ) ^ k) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega)) ?_
    intro k _ _
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (nWalk_nonneg _ _ _) (by positivity))
  refine le_trans ?_ hsub
  have hterm : ∀ k ∈ Finset.Icc 2 N, (((k + 1) / 2 : ℕ) : ℝ) *
      (nWalk (cube d R) k 0 / ((cube d R).card : ℝ) ^ k) - 3 * C / ((cube d R).card : ℝ) ^ 2 ≤
      (((k + 1) / 2 : ℕ) : ℝ) * (nWalk (stp d R) k 0 / ((stp d R).card : ℝ) ^ k) := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by have := (Finset.mem_Icc.mp hk).1; omega⟩
    set c : ℝ := (((n + 2 + 1) / 2 : ℕ) : ℝ) with hc
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hc1 : c ≤ 3 * (n + 1) / 2 := by
      have h1 : ((n + 2 + 1) / 2 : ℕ) * 2 ≤ n + 3 := by omega
      have h2 : c * 2 ≤ n + 3 := by rw [hc]; exact_mod_cast h1
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := nWalk_erase (zero_mem_cube d R) (n + 1) 0
    have h2 := hub_sq hd hC hub (n := n + 1) (by omega) 0
    have h3 : nWalk (stp d R) (n + 2) 0 / ((cube d R).card : ℝ) ^ (n + 2) ≤
        nWalk (stp d R) (n + 2) 0 / ((stp d R).card : ℝ) ^ (n + 2) := by
      have : 0 ≤ nWalk (stp d R) (n + 2) 0 := nWalk_nonneg _ _ _
      have hle : ((stp d R).card : ℝ) ≤ (cube d R).card := by rw [hQV]; linarith
      gcongr
    have h4 : nWalk (cube d R) (n + 2) 0 / ((cube d R).card : ℝ) ^ (n + 2) -
        ((n : ℝ) + 2) * (C / (((n : ℝ) + 1) ^ 2 * ((cube d R).card : ℝ) ^ 2)) ≤
        nWalk (stp d R) (n + 2) 0 / ((cube d R).card : ℝ) ^ (n + 2) := by
      rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      refine le_trans ?_ h1
      have h5 : ((n : ℝ) + 2) * (C / (((n : ℝ) + 1) ^ 2 * ((cube d R).card : ℝ) ^ 2)) *
          ((cube d R).card : ℝ) ^ (n + 2) = ((n : ℝ) + 2) * (((cube d R).card : ℝ) ^ (n + 1) *
          (C / ((((n + 1 : ℕ) : ℝ)) ^ 2 * (cube d R).card))) := by
        push_cast; rw [pow_succ _ (n + 1)]; field_simp
      rw [h5]
      have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
      push_cast at h6 ⊢
      linarith
    have h7 := mul_le_mul_of_nonneg_left (h4.trans h3) hc0
    refine le_trans ?_ h7
    rw [mul_sub]
    refine sub_le_sub_left ?_ _
    calc c * (((n : ℝ) + 2) * (C / (((n : ℝ) + 1) ^ 2 * ((cube d R).card : ℝ) ^ 2)))
        ≤ (3 * (n + 1) / 2) * ((2 * ((n : ℝ) + 1)) *
          (C / (((n : ℝ) + 1) ^ 2 * ((cube d R).card : ℝ) ^ 2))) := by
          gcongr
          linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = _ := by field_simp
  have h := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  refine le_trans ?_ h
  rw [bq]
  refine sub_le_sub_left ?_ _
  have h8 : ((Finset.Icc 2 N).card : ℝ) ≤ N := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 N).card ≤ N)
  calc ((Finset.Icc 2 N).card : ℝ) * (3 * C / ((cube d R).card : ℝ) ^ 2)
      ≤ N * (3 * C / ((cube d R).card : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

/-- Subcriticality from a second-order comparison along walks of one length. -/
private theorem no_infinite_cluster {m N : ℕ} (hm : 1 ≤ m) (hNm : N ≤ m)
    (hmV : 3 * m ≤ (stp d R).card)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) (hmε : m * ε ≤ 1)
    (hpV : p * (stp d R).card ≤ 1 + ε)
    (hmain : m * ε + (m * ε) ^ 2 + 30240 * C ^ 2 * ((m + 1 : ℕ) * harm (2 * m)) ^ 2 /
      ((cube d R).card : ℝ) ^ 2 <
        ((m - N : ℕ) : ℝ) * (bq d R N - 3 * C * N / ((cube d R).card : ℝ) ^ 2)) :
    gbernoulliLaw p hp0 hp1 {ω | ∃ x, (gcluster (rangeGraph d R) ω x).Infinite} = 0 := by
  set T := stp d R with hT
  have hV : 0 < T.card := by omega
  have hV' : (0 : ℝ) < T.card := by exact_mod_cast hV
  set μ : Measure (Sym2 (Fin d → ℤ) → Bool) := gbernoulliLaw p hp0 hp1 with hμ
  have hμp : IsProbabilityMeasure μ := by rw [hμ, gbernoulliLaw]; infer_instance
  have hopn : ∀ H, μ.real {η | Opn η H} = p ^ H.card := opn_prob hp0 hp1
  have hpow : ∀ k : ℕ, (p * T.card) ^ k ≤ Real.exp (k * ε) := by
    intro k
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) (hpV.trans ?_) k
    linarith [Real.add_one_le_exp ε]
  have key : ∃ b < 1, ∀ v : Fin d → ℤ, ∑ γ : Fin m → T, μ.real {η | Geo T η m (path v γ)} ≤ b := by
    rcases lt_or_ge (p * T.card) 1 with hlt | hge
    · refine ⟨(p * T.card) ^ m, pow_lt_one₀ (by positivity) hlt (by omega), fun v => ?_⟩
      calc _ ≤ ∑ _γ : Fin m → T, p ^ m := by
            refine Finset.sum_le_sum fun γ _ => ?_
            by_cases hw : Set.InjOn (path v γ) (Set.Iic m)
            · have hsub : {η : Sym2 (Fin d → ℤ) → Bool | Geo T η m (path v γ)} ⊆
                  {η | Opn η (seg (path v γ) m)} := fun η h => h.1
              refine (measureReal_mono hsub (measure_ne_top _ _)).trans (le_of_eq ?_)
              rw [hopn, card_seg hw]
            · have : {η : Sym2 (Fin d → ℤ) → Bool | Geo T η m (path v γ)} = ∅ := by
                ext η; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                exact fun h => hw h.injOn
              rw [this, measureReal_empty]; positivity
        _ = _ := by simp [mul_pow, mul_comm]
    · have hq := fun k h1 (h2 : k ≤ 3 * m) x =>
        stp_upper hd hC hub (n := k) h1 (h2.trans hmV) x
      have hΛ : ∀ k ≤ 3 * m, (p * T.card) ^ k ≤ 21 := by
        intro k hk
        refine (hpow k).trans ?_
        have h1 : (k : ℝ) * ε ≤ (3 : ℕ) * 1 := by
          have : (k : ℝ) ≤ 3 * m := by exact_mod_cast hk
          push_cast
          nlinarith
        refine (Real.exp_le_exp.mpr h1).trans ?_
        rw [Real.exp_nat_mul]
        have h2 := Real.exp_one_lt_d9
        have h3 := Real.exp_pos 1
        calc Real.exp 1 ^ 3 ≤ (2.75 : ℝ) ^ 3 := by gcongr; linarith
          _ ≤ 21 := by norm_num
      have hQ0 : (0 : ℝ) ≤ 3 * C / (cube d R).card := by positivity
      refine ⟨_, ?_, fun v => geo_sum (stp_symm d R) hV hQ0 hp0 hΛ hq hopn le_rfl hge v⟩
      have h1 : (p * T.card) ^ m ≤ 1 + m * ε + (m * ε) ^ 2 := by
        refine (hpow m).trans ?_
        have h2 := Real.abs_exp_sub_one_sub_id_le (x := m * ε)
          (by rw [abs_of_nonneg (by positivity)]; exact hmε)
        linarith [(abs_le.mp h2).2]
      have h2 := tri_main m N hNm (fun k => nWalk T k 0 / (T.card : ℝ) ^ k)
        fun k => div_nonneg (nWalk_nonneg _ _ _) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (stp_lower hd hC hub N hV)
        (Nat.cast_nonneg (α := ℝ) (m - N))
      have h4 : 160 * 21 * (3 * C / (cube d R).card) ^ 2 * ((m + 1 : ℕ) * harm (2 * m)) ^ 2 =
        30240 * C ^ 2 * ((m + 1 : ℕ) * harm (2 * m)) ^ 2 / ((cube d R).card : ℝ) ^ 2 := by
        rw [div_pow]; ring
      rw [h4]
      linarith
  obtain ⟨b, hb, hbv⟩ := key
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hfin : ∀ x, {y | (rangeGraph d R).Adj x y}.Finite := by
    intro x
    refine ((T.finite_toSet).preimage (f := fun y => y - x)
      (fun a _ b _ h => sub_left_injective h)).subset ?_
    intro y hy
    exact (adj_iff d R x y).mp hy
  have h := no_infinite_of_sphere (G := rangeGraph d R) hfin
    (fun _ : Sym2 (Fin d → ℤ) => bernoulliMeasure true false ⟨p, hp0, hp1⟩) m'
    (ρ := ENNReal.ofReal b) (by rw [ENNReal.ofReal_lt_one]; exact hb) (fun v => by
      refine (sphere_sum _ (stp_symm d R) (adj_iff d R) v m').trans ?_
      have h1 : ∑ γ : Fin (m' + 1) → T, μ {η | Geo T η (m' + 1) (path v γ)} =
          ENNReal.ofReal (∑ γ : Fin (m' + 1) → T, μ.real {η | Geo T η (m' + 1) (path v γ)}) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
        exact Finset.sum_congr rfl fun γ _ => (ofReal_measureReal (measure_ne_top _ _)).symm
      exact h1.le.trans (ENNReal.ofReal_le_ofReal (hbv v)))
  refine measure_mono_null ?_ h
  rintro ω ⟨x, hx⟩
  exact ⟨x, hx.mono (gcluster_subset _ _ _)⟩

private theorem correction_ge {m N : ℕ} (hm : 1 ≤ m) (hNm : N ≤ m) (hmV : 3 * m ≤ (stp d R).card)
    {ε : ℝ} (hε : 0 ≤ ε) (hmε : m * ε ≤ 1)
    (hmain : m * ε + (m * ε) ^ 2 + 30240 * C ^ 2 * ((m + 1 : ℕ) * harm (2 * m)) ^ 2 /
      ((cube d R).card : ℝ) ^ 2 <
        ((m - N : ℕ) : ℝ) * (bq d R N - 3 * C * N / ((cube d R).card : ℝ) ^ 2)) :
    ε ≤ criticalCorrection d R := by
  have hV3 : (3 : ℝ) ≤ (stp d R).card := by exact_mod_cast (by omega : 3 ≤ (stp d R).card)
  have hV' : (0 : ℝ) < (stp d R).card := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε1 : ε ≤ 1 := by nlinarith
  have hcard : (2 * ((R : ℤ) : ℝ) + 1) ^ d - 1 = (stp d R).card := by
    have h1 : ((cube d R).card : ℝ) = (stp d R).card + 1 := by exact_mod_cast (stp_card d R).symm
    rw [cube_card] at h1
    push_cast at h1 ⊢
    linarith
  have h : (1 + ε) / (stp d R).card ≤ criticalProb (rangeGraph d R) := by
    refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
    rintro p (rfl | ⟨hp0, hp1, hpos⟩)
    · rw [div_le_one hV']; linarith
    · by_contra hcon
      push Not at hcon
      rw [lt_div_iff₀ hV'] at hcon
      exact hpos.ne' (no_infinite_cluster hd hC hub hm hNm hmV hp0 hp1 hε hmε hcon.le hmain)
  rw [criticalCorrection, hcard]
  rw [div_le_iff₀ hV'] at h
  linarith
end Bridge

section Asym
open Filter Topology
open WantedExt.Biology.RangeRSIRCriticalProbabilityWanted

private theorem half_ratio : Tendsto (fun R : ℕ => (R : ℝ) / (2 * R + 1)) atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_natCast_div_add_atTop (1 / 2 : ℝ)).const_mul (1 / 2)
  rw [mul_one] at h
  refine h.congr fun R => ?_
  have : (0 : ℝ) < (R : ℝ) + 1 / 2 := by positivity
  field_simp

private theorem cube_card_real (d R : ℕ) : ((cube d R).card : ℝ) = (2 * R + 1 : ℝ) ^ d := by
  rw [cube_card]; push_cast; ring

private theorem inv_odd : Tendsto (fun R : ℕ => (1 : ℝ) / (2 * R + 1)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine squeeze_zero (fun R => by positivity) (fun R => ?_) h
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) R]

private theorem ratio_tendsto (d : ℕ) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ d / (cube d R).card) atTop (𝓝 (((2 : ℝ) ^ d)⁻¹)) := by
  have h := half_ratio.pow d
  rw [one_div, inv_pow] at h
  refine h.congr fun R => ?_
  rw [cube_card_real, div_pow]

private theorem inv_card_tendsto {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun R : ℕ => (1 : ℝ) / (cube d R).card) atTop (𝓝 0) := by
  have h := inv_odd.pow d
  rw [zero_pow hd] at h
  refine h.congr fun R => ?_
  rw [cube_card_real, div_pow, one_pow]

private theorem shell_tendsto (d k : ℕ) : Tendsto (fun R : ℕ =>
    (((cube d (R + k)).card : ℝ) - (cube d R).card) / (cube d R).card) atTop (𝓝 0) := by
  have h := ((((inv_odd.const_mul (2 * (k : ℝ))).const_add 1).pow d).sub_const 1)
  rw [mul_zero, add_zero, one_pow, sub_self] at h
  refine h.congr fun R => ?_
  have h0 : (0 : ℝ) < 2 * R + 1 := by positivity
  rw [cube_card_real, cube_card_real, sub_div, div_self (by positivity), ← div_pow]
  congr 2
  push_cast
  field_simp
  ring

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → (Fin d → ℝ)}

/-- Upper bound `O(k ^ (-d / 2))` for the return probabilities of the continuous walk. -/
private theorem return_decay (hu : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume)
    (hi : iIndepFun Y P) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      returnProbability P Y k ≤ C / Real.sqrt ((k + 1 : ℕ) : ℝ) ^ d := by
  obtain ⟨C, hC, h⟩ := cube_upper d
  refine ⟨C, hC, fun k hk => ?_⟩
  have h1 := (shell_tendsto d k).const_add (C / Real.sqrt ((k + 1 : ℕ) : ℝ) ^ d)
  rw [add_zero] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  refine (return_le hu hi R k hk).trans (add_le_add_left ?_ _)
  have hQ : (0 : ℝ) < (cube d R).card := by rw [cube_card_real]; positivity
  have h2 := h R hR (k + 1) (by omega) 0
  have hs : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  calc ((cube d R).card : ℝ) * (nWalk (cube d R) (k + 1) 0 / ((cube d R).card : ℝ) ^ (k + 1))
      ≤ (cube d R).card * (((cube d R).card : ℝ) ^ (k + 1) *
          (C / (Real.sqrt ((k + 1 : ℕ) : ℝ) ^ d * (cube d R).card)) /
            ((cube d R).card : ℝ) ^ (k + 1)) := by gcongr
    _ = _ := by field_simp

omit [IsProbabilityMeasure P] in
private theorem collisionTerm_nonneg (k : ℕ) : 0 ≤ collisionTerm P Y k :=
  mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

private theorem collision_summable (hd : 5 ≤ d)
    (hu : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume)
    (hi : iIndepFun Y P) : Summable (collisionTerm P Y) := by
  obtain ⟨C, hC, h⟩ := return_decay hu hi
  have hs : Summable fun k : ℕ => C * (1 / ((k + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
    ((summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))).mul_left C
  refine Summable.of_nonneg_of_le collisionTerm_nonneg (fun k => ?_) hs
  have hk : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
  have h1 := h (k + 1) (by omega)
  have h2 : (((k + 3) / 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (k + 3) / 2 ≤ k + 2)
  have h3 : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
      Real.sqrt ((k + 2 : ℕ) : ℝ) ^ d := by
    calc _ = ((k + 2 : ℕ) : ℝ) ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' hk.le (by norm_num)]; norm_num
      _ = Real.sqrt ((k + 2 : ℕ) : ℝ) ^ 5 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (Real.one_le_sqrt.mpr hk1) hd
  calc collisionTerm P Y k ≤ ((k + 2 : ℕ) : ℝ) * (C / Real.sqrt ((k + 2 : ℕ) : ℝ) ^ d) := by
        rw [collisionTerm]
        exact mul_le_mul h2 h1 measureReal_nonneg hk.le
    _ ≤ ((k + 2 : ℕ) : ℝ) * (C / (((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
        gcongr
    _ = _ := by field_simp

private theorem sum_Icc_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 (n + 1), f k = ∑ j ∈ Finset.range n, f (j + 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Discrete return probabilities dominate the continuous ones up to a boundary layer. -/
private theorem bq_ge (hu : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume)
    (hi : iIndepFun Y P) (R n : ℕ) :
    ∑ j ∈ Finset.range n, (((j + 3) / 2 : ℕ) : ℝ) * (returnProbability P Y (j + 1) -
      (((cube d (R + (j + 1))).card : ℝ) - (cube d R).card) / (cube d R).card) ≤
      (cube d R).card * bq d R (n + 1) := by
  rw [bq, sum_Icc_two, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := return_le hu hi R (j + 1) (by omega)
  have h1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h)
    (Nat.cast_nonneg (α := ℝ) ((j + 3) / 2))
  refine h1.trans (le_of_eq ?_)
  have e : j + 2 + 1 = j + 3 := rfl
  have e' : j + 1 + 1 = j + 2 := rfl
  rw [e, e']; ring

omit [IsProbabilityMeasure P] in
private theorem first_term (hu : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume) :
    collisionTerm P Y 0 = 1 := by
  have h1 : returnProbability P Y 1 = 1 := by
    have h2 := (hu 0).measure_preimage (measurableSet_Icc (a := (-1 : Fin d → ℝ)) (b := 1))
    have h3 : {ω | (∑ j ∈ Finset.range 1, Y j ω) ∈ Set.Icc (-1 : Fin d → ℝ) 1} =
        Y 0 ⁻¹' Set.Icc (-1) 1 := by ext ω; simp
    rw [returnProbability, h3, measureReal_def, h2, Set.inter_self, ENNReal.div_self]
    · simp
    · rw [Real.volume_Icc_pi]; simp
    · rw [Real.volume_Icc_pi]; simp
  simp [collisionTerm, h1]

private theorem three_mul_le_stp {d : ℕ} (hd : d ≠ 0) {m R : ℕ} (h : 3 * m ≤ 2 * R) :
    3 * m ≤ (stp d R).card := by
  have h1 := stp_card d R
  rw [cube_card] at h1
  have h2 : 2 * R + 1 ≤ (2 * R + 1) ^ d := Nat.le_self_pow hd _
  omega

/-- The lower bound when the series of collision terms converges. -/
private theorem high_dim (hd : 4 ≤ d)
    (hu : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume)
    (hi : iIndepFun Y P) (hs : Summable (collisionTerm P Y)) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < ((2 : ℝ) ^ d)⁻¹ * ∑' k : ℕ, collisionTerm P Y k) :
    ∀ᶠ R : ℕ in atTop, θ / (R : ℝ) ^ d ≤ criticalCorrection d R := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨C, hC, hub⟩ := cube_upper d
  obtain ⟨n, hn⟩ := ((hs.hasSum.tendsto_sum_nat.const_mul (((2 : ℝ) ^ d)⁻¹)).eventually
    (lt_mem_nhds hθ)).exists
  set s : ℝ := ((2 : ℝ) ^ d)⁻¹ * ∑ k ∈ Finset.range n, collisionTerm P Y k with hsdef
  obtain ⟨l, hl⟩ := exists_nat_gt (((n + 1 : ℕ) : ℝ) * θ / (s - θ))
  rw [div_lt_iff₀ (by linarith)] at hl
  set m : ℕ := l + (n + 1) with hm
  set K : ℝ := 30240 * C ^ 2 * ((m + 1 : ℕ) * harm (2 * m)) ^ 2 with hK
  let B : ℕ → ℝ := fun R => ∑ j ∈ Finset.range n, (((j + 3) / 2 : ℕ) : ℝ) *
    (returnProbability P Y (j + 1) -
      (((cube d (R + (j + 1))).card : ℝ) - (cube d R).card) / (cube d R).card)
  have hB : Tendsto B atTop (𝓝 (∑ k ∈ Finset.range n, collisionTerm P Y k)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have h := ((shell_tendsto d (j + 1)).const_sub (returnProbability P Y (j + 1))).const_mul
      (((j + 3) / 2 : ℕ) : ℝ)
    rw [sub_zero] at h
    exact h
  have hw : Tendsto (fun R : ℕ => 1 / (R : ℝ) ^ d) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow d
    rw [zero_pow hd0] at h
    refine h.congr fun R => ?_
    rw [div_pow, one_pow]
  have hu' := ratio_tendsto d
  have hv := inv_card_tendsto hd0
  have hg := (((((hB.mul hu').sub ((hu'.mul hv).const_mul (3 * C * (n + 1 : ℕ)))).const_mul
    (l : ℝ)).sub_const (m * θ)).sub (hw.const_mul ((m * θ) ^ 2))).sub ((hu'.mul hv).const_mul K)
  have hlim : 0 < (l : ℝ) * ((∑ k ∈ Finset.range n, collisionTerm P Y k) * ((2 : ℝ) ^ d)⁻¹ -
      3 * C * (n + 1 : ℕ) * (((2 : ℝ) ^ d)⁻¹ * 0)) - m * θ - (m * θ) ^ 2 * 0 -
      K * (((2 : ℝ) ^ d)⁻¹ * 0) := by
    have h1 : (∑ k ∈ Finset.range n, collisionTerm P Y k) * ((2 : ℝ) ^ d)⁻¹ = s := by
      rw [hsdef, mul_comm]
    rw [h1, hm]
    push_cast at hl ⊢
    linarith
  have hε1 := hw.const_mul (m * θ)
  rw [mul_zero] at hε1
  filter_upwards [hg.eventually (lt_mem_nhds hlim), eventually_ge_atTop (3 * m + 1),
    hε1.eventually (gt_mem_nhds zero_lt_one)] with R hR1 hR2 hR3
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hRd : (0 : ℝ) < (R : ℝ) ^ d := by positivity
  have hQ : (0 : ℝ) < (cube d R).card := by rw [cube_card_real]; positivity
  refine correction_ge hd hC (hub R (by omega)) (m := m) (N := n + 1) (by omega)
    (by omega) (three_mul_le_stp hd0 (by omega)) (by positivity) ?_ ?_
  · refine le_of_eq_of_le ?_ hR3.le
    ring
  · have hb := bq_ge hu hi R n
    have hml : m - (n + 1) = l := by omega
    rw [hml, ← hK]
    have hb' : B R / (cube d R).card ≤ bq d R (n + 1) := by
      rw [div_le_iff₀ hQ, mul_comm]; exact hb
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hb'
      (3 * C * (n + 1 : ℕ) / ((cube d R).card : ℝ) ^ 2)) (Nat.cast_nonneg (α := ℝ) l)
    refine lt_of_lt_of_le ?_ h1
    rw [← sub_pos]
    have h2 := div_pos hR1 hRd
    refine h2.trans_eq ?_
    field_simp
    ring
end Asym

section Four
open Filter Topology
open WantedExt.Biology.RangeRSIRCriticalProbabilityWanted

private theorem harm_le (n : ℕ) : harm n ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic] at h
  rw [harm, Finset.sum_range_succ']
  push_cast at h
  simpa [one_div] using h

private theorem log_le_sum {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    Real.log ((N : ℝ) + 1) - Real.log a ≤ ∑ k ∈ Finset.Icc a N, 1 / (k : ℝ) := by
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  induction N with
  | zero =>
    have h0 : 0 ≤ ∑ k ∈ Finset.Icc a 0, 1 / (k : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    simp only [Nat.cast_zero, zero_add, Real.log_one]
    linarith
  | succ N ih =>
    by_cases h : a ≤ N + 1
    · rw [Finset.sum_Icc_succ_top h]
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (x := ((N : ℝ) + 1 + 1) / ((N : ℝ) + 1))
        (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h1
      have h2 : ((N : ℝ) + 1 + 1) / ((N : ℝ) + 1) - 1 = 1 / ((N : ℝ) + 1) := by field_simp; ring
      push_cast
      linarith
    · have h0 : 0 ≤ ∑ k ∈ Finset.Icc a (N + 1), 1 / (k : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have h1 : Real.log (((N + 1 : ℕ) : ℝ) + 1) ≤ Real.log a :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : N + 1 + 1 ≤ a))
      linarith

/-- Logarithmic growth of the weighted return probabilities in dimension four. -/
private theorem four_lower {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∃ a : ℕ, 1 ≤ a ∧
    ∀ R : ℕ, 1 ≤ R → ∀ N : ℕ, (1 - t) ^ 4 * (9 / (8 * Real.pi ^ 2)) /
      ((R : ℝ) * (R + 1)) ^ 2 * (Real.log ((N : ℝ) + 1) - Real.log a) ≤ bq 4 R N := by
  obtain ⟨a₀, -, hlow⟩ := count_lower t h0 h1
  refine ⟨a₀ + 2, by omega, fun R hR N => ?_⟩
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hpi := Real.pi_pos
  refine (mul_le_mul_of_nonneg_left (log_le_sum (by omega) N) (by positivity)).trans ?_
  rw [Finset.mul_sum, bq]
  have hw : ∀ k : ℕ, nWalk (cube 4 R) k 0 / ((cube 4 R).card : ℝ) ^ k =
      (nWalk (seg1 R) k 0 / (2 * R + 1 : ℝ) ^ k) ^ 4 := by
    intro k
    rw [nWalk_cube, cube_card_real, div_pow, ← pow_mul, ← pow_mul, mul_comm 4 k]
    simp
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_left (by omega : 2 ≤ a₀ + 2)) fun k _ _ => ?_)
  · have hk1 := (Finset.mem_Icc.mp hk).1
    have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h2 := hlow R hR k (by omega)
    rw [hw]
    have hx : (0 : ℝ) ≤ k * (R * (R + 1) / 3) := by positivity
    have s1 : √(k * (R * (R + 1) / 3) : ℝ) ^ 4 = (k * (R * (R + 1) / 3) : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hx]
    have s2 : √(2 * Real.pi) ^ 4 = (2 * Real.pi) ^ 2 := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    have h3 : ((1 - t) * ((√(2 * Real.pi))⁻¹ / √(k * (R * (R + 1) / 3)))) ^ 4 ≤
        (nWalk (seg1 R) k 0 / (2 * R + 1 : ℝ) ^ k) ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) h2 4
    rw [mul_pow, div_pow, inv_pow, s1, s2] at h3
    have h4 : (k : ℝ) / 2 ≤ (((k + 1) / 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : k ≤ (k + 1) / 2 * 2)
    refine le_trans (le_of_eq ?_) (mul_le_mul h4 h3 (by positivity) (Nat.cast_nonneg _))
    field_simp
    norm_num
  · rw [hw]; positivity

private theorem exists_margin {θ : ℝ} (hθ : θ < 9 / (2 * Real.pi ^ 2)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ θ < (1 - t) ^ 4 * (9 / (8 * Real.pi ^ 2)) * (4 - t) := by
  have hc : Continuous fun t : ℝ => (1 - t) ^ 4 * (9 / (8 * Real.pi ^ 2)) * (4 - t) := by fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : θ < (1 - 0) ^ 4 * (9 / (8 * Real.pi ^ 2)) * (4 - 0) := by
    refine hθ.trans_eq ?_
    have := Real.pi_pos
    field_simp
    norm_num
  obtain ⟨t, h1, h2⟩ := ((h.eventually (lt_mem_nhds h0)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨t, h2.1, h2.2, h1⟩

/-- The comparison of all terms for one large range in dimension four. -/
private theorem four_arith {l X r4 y ℓ q h' θ C A ρ g₁ Q S H M b w : ℝ} (hl : 0 ≤ l) (hX : 1 ≤ X)
    (hr4 : 0 < r4) (hℓ : 0 < ℓ) (hC : 1 ≤ C) (hy : y = X / r4) (hyq : y ≤ q)
    (hQ : r4 ≤ Q) (hH0 : 0 ≤ H) (hH : H ≤ h' * ℓ) (hM : M = (l + 1) * X)
    (hS : S = (M + 1) * H) (hw : w = M * (θ * ℓ / r4))
    (hb : A * ρ * (g₁ * ℓ) / r4 ≤ b)
    (hg : 0 < l * (A * (ρ * g₁) - 3 * C * (q * ℓ⁻¹)) - (l + 1) * θ - ((l + 1) * θ) ^ 2 * (q * ℓ) -
      4 * (30240 * C ^ 2) * (l + 1) ^ 2 * ((q * ℓ) * h' ^ 2)) :
    w + w ^ 2 + 30240 * C ^ 2 * S ^ 2 / Q ^ 2 < l * X * (b - 3 * C * X / Q ^ 2) := by
  have hX0 : 0 < X := by linarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hQ0 : 0 < Q := by linarith
  have hω : 0 < y * ℓ := by positivity
  have hωq : y * ℓ ≤ q * ℓ := mul_le_mul_of_nonneg_right hyq hℓ.le
  have e1 : w = y * ℓ * ((l + 1) * θ) := by rw [hw, hM, hy]; field_simp
  have e2 : w ^ 2 ≤ y * ℓ * (((l + 1) * θ) ^ 2 * (q * ℓ)) := by
    rw [e1]
    calc (y * ℓ * ((l + 1) * θ)) ^ 2 = y * ℓ * (((l + 1) * θ) ^ 2 * (y * ℓ)) := by ring
      _ ≤ _ := by gcongr
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hS1 : S ≤ 2 * ((l + 1) * X) * (h' * ℓ) := by
    rw [hS, ← hM]
    exact mul_le_mul (by linarith) hH hH0 (by linarith)
  have hS0 : 0 ≤ S := by rw [hS]; exact mul_nonneg (by linarith) hH0
  have e3 : 30240 * C ^ 2 * S ^ 2 / Q ^ 2 ≤
      y * ℓ * (4 * (30240 * C ^ 2) * (l + 1) ^ 2 * ((q * ℓ) * h' ^ 2)) := by
    calc 30240 * C ^ 2 * S ^ 2 / Q ^ 2
        ≤ 30240 * C ^ 2 * (2 * ((l + 1) * X) * (h' * ℓ)) ^ 2 / r4 ^ 2 := by gcongr
      _ = y * ℓ * (4 * (30240 * C ^ 2) * (l + 1) ^ 2 * ((y * ℓ) * h' ^ 2)) := by
          rw [hy]; field_simp; ring
      _ ≤ _ := by gcongr
  have e4 : y * ℓ * (l * (A * (ρ * g₁))) ≤ l * X * b := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [hy]; ring
  have e5 : l * X * (3 * C * X / Q ^ 2) ≤ y * ℓ * (l * (3 * C * (q * ℓ⁻¹))) := by
    calc l * X * (3 * C * X / Q ^ 2) ≤ l * X * (3 * C * X / r4 ^ 2) := by gcongr
      _ = y * ℓ * (l * (3 * C * (y * ℓ⁻¹))) := by rw [hy]; field_simp
      _ ≤ _ := by gcongr
  have h1 := mul_pos hω hg
  rw [mul_sub (l * X)]
  nlinarith [h1, e1, e2, e3, e4, e5]

/-- The lower bound with its logarithmic factor in dimension four. -/
private theorem four_dim {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 9 / (2 * Real.pi ^ 2)) :
    ∀ᶠ R : ℕ in atTop, θ * Real.log R / (R : ℝ) ^ 4 ≤ criticalCorrection 4 R := by
  obtain ⟨t, ht0, ht1, hts⟩ := exists_margin hθ
  obtain ⟨C, hC, hub⟩ := cube_upper 4
  obtain ⟨a, ha, hlow⟩ := four_lower ht0 ht1
  set A : ℝ := (1 - t) ^ 4 * (9 / (8 * Real.pi ^ 2)) with hA
  obtain ⟨l, hl⟩ := exists_nat_gt (θ / (A * (4 - t) - θ))
  rw [div_lt_iff₀ (by linarith)] at hl
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hi : Tendsto (fun R : ℕ => (Real.log R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hcast)
  have hq : Tendsto (fun R : ℕ => (R : ℝ) ^ (-t)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ht0).comp hcast
  have hql : Tendsto (fun R : ℕ => (R : ℝ) ^ (-t) * Real.log R) atTop (𝓝 0) := by
    refine ((isLittleO_log_rpow_atTop ht0).tendsto_div_nhds_zero.comp hcast).congr fun R => ?_
    simp only [Function.comp]
    rw [Real.rpow_neg (Nat.cast_nonneg R), div_eq_inv_mul]
  have hr : Tendsto (fun R : ℕ => ((R : ℝ) / (R + 1)) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
  set κ : ℝ := 1 + Real.log (2 * (l + 1)) with hκ
  have hh : Tendsto (fun R : ℕ => κ * (Real.log R)⁻¹ + 4) atTop (𝓝 (κ * 0 + 4)) :=
    (hi.const_mul κ).add_const 4
  have hg := (((((hr.mul ((hi.const_mul (Real.log a)).const_sub (4 - t))).const_mul A).sub
    ((hq.mul hi).const_mul (3 * C))).const_mul (l : ℝ)).sub_const ((l + 1) * θ)).sub
      (hql.const_mul (((l + 1) * θ) ^ 2)) |>.sub
      ((hql.mul (hh.pow 2)).const_mul (4 * (30240 * C ^ 2) * ((l : ℝ) + 1) ^ 2))
  have hlim : 0 < (l : ℝ) * (A * (1 * (4 - t - Real.log a * 0)) - 3 * C * (0 * 0)) -
      (l + 1) * θ - ((l + 1) * θ) ^ 2 * 0 -
      4 * (30240 * C ^ 2) * ((l : ℝ) + 1) ^ 2 * (0 * (κ * 0 + 4) ^ 2) := by
    simp only [mul_zero, zero_mul, sub_zero, one_mul]
    linarith
  have c1 := hq.const_mul ((l : ℝ) + 1)
  have c2 := hql.const_mul (((l : ℝ) + 1) * θ)
  rw [mul_zero] at c1 c2
  filter_upwards [hg.eventually (lt_mem_nhds hlim), c1.eventually (gt_mem_nhds zero_lt_one),
    c2.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 2] with R hR1 hR2 hR3 hR4
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR4
  have hR0 : (0 : ℝ) < R := by linarith
  have hℓ : 0 < Real.log R := Real.log_pos (by linarith)
  have hr4 : (0 : ℝ) < (R : ℝ) ^ 4 := by positivity
  set x₀ : ℝ := (R : ℝ) ^ (4 - t) with hx₀
  have hx₀q : x₀ = (R : ℝ) ^ (-t) * (R : ℝ) ^ 4 := by
    rw [hx₀, sub_eq_add_neg, add_comm, Real.rpow_add hR0]
    congr 1
    exact_mod_cast Real.rpow_natCast (R : ℝ) 4
  have hx₀1 : 1 ≤ x₀ := Real.one_le_rpow (by linarith) (by linarith)
  set N : ℕ := ⌊x₀⌋₊ with hN
  have hN1 : (N : ℝ) ≤ x₀ := Nat.floor_le (by linarith)
  have hN2 : x₀ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNpos : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx₀1)
  have hNpos' : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hq1 : (R : ℝ) ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hNR : (N : ℝ) ≤ (R : ℝ) ^ 4 := by
    refine hN1.trans ?_
    rw [hx₀q]
    exact mul_le_of_le_one_left hr4.le hq1
  have hlogN : (4 - t) * Real.log R ≤ Real.log ((N : ℝ) + 1) := by
    rw [← Real.log_rpow hR0]
    exact Real.log_le_log (by linarith) hN2.le
  have hyq : (N : ℝ) / (R : ℝ) ^ 4 ≤ (R : ℝ) ^ (-t) := by
    rw [div_le_iff₀ hr4, ← hx₀q]; exact hN1
  have hmcast : (((l + 1) * N : ℕ) : ℝ) = ((l : ℝ) + 1) * N := by push_cast; ring
  have hmR : (((l + 1) * N : ℕ) : ℝ) ≤ (R : ℝ) ^ 4 := by
    rw [hmcast]
    calc ((l : ℝ) + 1) * N ≤ (l + 1) * ((R : ℝ) ^ (-t) * (R : ℝ) ^ 4) := by
          rw [← hx₀q]; gcongr
      _ = ((l + 1) * (R : ℝ) ^ (-t)) * (R : ℝ) ^ 4 := by ring
      _ ≤ 1 * (R : ℝ) ^ 4 := by gcongr
      _ = _ := one_mul _
  have hmV : 3 * ((l + 1) * N) ≤ (stp 4 R).card := by
    have h1 := stp_card 4 R
    rw [cube_card] at h1
    have h2 : (l + 1) * N ≤ R ^ 4 := by exact_mod_cast hmR
    have h3 : (2 * R + 1) ^ 4 = 16 * R ^ 4 + 32 * R ^ 3 + 24 * R ^ 2 + 8 * R + 1 := by ring
    omega
  have hQr : (R : ℝ) ^ 4 ≤ (cube 4 R).card := by
    rw [cube_card_real]; gcongr; linarith
  refine correction_ge le_rfl hC (hub R (by omega)) (m := (l + 1) * N) (N := N)
    (Nat.mul_pos (Nat.succ_pos l) hNpos) (Nat.le_mul_of_pos_left N (Nat.succ_pos l)) hmV
    (by positivity) ?_ ?_
  · rw [hmcast]
    calc ((l : ℝ) + 1) * N * (θ * Real.log R / (R : ℝ) ^ 4)
        = (l + 1) * θ * ((N : ℝ) / (R : ℝ) ^ 4 * Real.log R) := by ring
      _ ≤ (l + 1) * θ * ((R : ℝ) ^ (-t) * Real.log R) := by gcongr
      _ ≤ 1 := hR3.le
  · have hsub : ((l + 1) * N - N : ℕ) = l * N := by rw [Nat.succ_mul, Nat.add_sub_cancel]
    rw [hsub, show ((l * N : ℕ) : ℝ) = l * N from Nat.cast_mul l N]
    have hharm : harm (2 * ((l + 1) * N)) ≤ (κ * (Real.log R)⁻¹ + 4) * Real.log R := by
      refine (harm_le _).trans ?_
      have h1 : ((2 * ((l + 1) * N) : ℕ) : ℝ) = (2 * ((l : ℝ) + 1)) * N := by push_cast; ring
      rw [h1, Real.log_mul (by positivity) (by positivity), add_mul,
        inv_mul_cancel_right₀ hℓ.ne']
      have h2 : Real.log N ≤ 4 * Real.log R := by
        have h3 := Real.log_le_log (by linarith) hNR
        rw [Real.log_pow] at h3
        exact_mod_cast h3
      linarith
    refine four_arith (l := l) (X := N) (r4 := (R : ℝ) ^ 4) (y := (N : ℝ) / (R : ℝ) ^ 4)
      (ℓ := Real.log R) (q := (R : ℝ) ^ (-t)) (h' := κ * (Real.log R)⁻¹ + 4) (θ := θ) (C := C)
      (A := A) (ρ := ((R : ℝ) / (R + 1)) ^ 2) (g₁ := 4 - t - Real.log a * (Real.log R)⁻¹)
      (H := harm (2 * ((l + 1) * N))) (M := (((l + 1) * N : ℕ) : ℝ))
      (S := (((l + 1) * N + 1 : ℕ) : ℝ) * harm (2 * ((l + 1) * N)))
      (Nat.cast_nonneg l) hNpos' hr4 hℓ hC rfl hyq hQr (harm_nonneg _) hharm hmcast
      (by rw [Nat.cast_add_one]) rfl ?_ hR1
    refine le_trans (le_of_eq ?_) (hlow R (by omega) N |>.trans' (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hlogN (Real.log a)) (by positivity)))
    rw [sub_mul (4 - t) (Real.log a * (Real.log R)⁻¹) (Real.log R), mul_assoc (Real.log a),
      inv_mul_cancel₀ hℓ.ne', mul_one, div_pow, mul_pow]
    field_simp
end Four

end Domains.Biology.Epidemiology.RangeRSIRCriticalProbability

namespace WantedExt.Biology.RangeRSIRCriticalProbabilityWanted

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
open Domains.Biology.Epidemiology.RangeRSIRCriticalProbability

/-- **Lower bound on the critical infection probability of range-`R` SIR epidemics.**
For `4 ≤ d ≤ 6`, the increments `Y` are independent and each is uniform on the continuous
cube `[-1,1]^d` with respect to Lebesgue measure. Writing `Uₖ` for their first `k`-step sum,
`b₄ = 9/(2π²)` and, for `d = 5,6`,
`b_d = 2⁻ᵈ ∑_{k≥1} floor((k+2)/2) P(Uₖ ∈ [-1,1]^d)`.
The latter series is summable. Every real `θ < b_d` admits a positive cutoff `c` such that
for every integer `R > c`, `p_c(R)V(R)-1 ≥ θ log R/R⁴` in dimension four and
`p_c(R)V(R)-1 ≥ θ/Rᵈ` in dimensions five and six.
The corresponding rescaled liminf is at least `b_d`. The liminf is taken in `EReal` to allow
an infinite value; nonpositive ranges are irrelevant to the filter `atTop`.

Source: Jieliang Hong, "A lower bound for pc in range-R bond percolation in four, five and
six dimensions", Stochastic Processes and their Applications 185 (2025), 104637,
https://doi.org/10.1016/j.spa.2025.104637; preprint https://doi.org/10.48550/arXiv.2307.01466,
Theorem 1.1, equations (1.5)–(1.8). The probability-space, uniform-law and independence
hypotheses spell out the source's i.i.d. increments. -/
public theorem critical_probability_lower_bound
    (d : ℕ) (hd4 : 4 ≤ d) (hd6 : d ≤ 6)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → (Fin d → ℝ))
    (huniform : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume)
    (hindependent : iIndepFun Y P) :
    (d ≠ 4 → Summable (collisionTerm P Y)) ∧
    (∀ θ : ℝ, θ < collisionConstant d P Y →
      ∃ c : ℝ, 0 < c ∧ ∀ R : ℤ, c < (R : ℝ) →
        (if d = 4 then θ * Real.log (R : ℝ) / (R : ℝ) ^ 4
         else θ / (R : ℝ) ^ d) ≤ criticalCorrection d R) ∧
    (collisionConstant d P Y : EReal) ≤
      liminf (fun R : ℤ =>
        ((if d = 4 then criticalCorrection d R * (R : ℝ) ^ 4 / Real.log (R : ℝ)
          else criticalCorrection d R * (R : ℝ) ^ d) : EReal)) atTop := by
  have hsum : d ≠ 4 → Summable (collisionTerm P Y) := fun h =>
    collision_summable (by omega) huniform hindependent
  have hpos : 0 < collisionConstant d P Y := by
    rw [collisionConstant]
    split_ifs with h
    · positivity
    · refine mul_pos (by positivity) ?_
      have h1 := (hsum h).le_tsum 0 fun k _ => collisionTerm_nonneg k
      rw [first_term huniform] at h1
      linarith
  have hmain : ∀ θ : ℝ, θ < collisionConstant d P Y →
      ∃ c : ℝ, 0 < c ∧ ∀ R : ℤ, c < (R : ℝ) →
        (if d = 4 then θ * Real.log (R : ℝ) / (R : ℝ) ^ 4
         else θ / (R : ℝ) ^ d) ≤ criticalCorrection d R := by
    intro θ hθ
    have hθ' : max θ 0 < collisionConstant d P Y := max_lt hθ hpos
    have hev : ∀ᶠ R : ℕ in atTop, (if d = 4 then max θ 0 * Real.log (R : ℝ) / (R : ℝ) ^ 4
        else max θ 0 / (R : ℝ) ^ d) ≤ criticalCorrection d R := by
      rw [collisionConstant] at hθ'
      by_cases h : d = 4
      · subst h
        simp only [ite_true] at hθ' ⊢
        exact four_dim (le_max_right _ _) hθ'
      · simp only [h, ite_false] at hθ' ⊢
        exact high_dim hd4 huniform hindependent (hsum h) (le_max_right _ _) hθ'
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
    refine ⟨R₀ + 1, by positivity, fun R hR => ?_⟩
    have hRpos : 0 ≤ R := by
      have : (0 : ℝ) < R := lt_trans (by positivity) hR
      exact_mod_cast this.le
    lift R to ℕ using hRpos
    simp only [Int.cast_natCast] at hR ⊢
    have hR1 : (1 : ℝ) ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
    have hlog : 0 ≤ Real.log R := Real.log_nonneg hR1
    refine le_trans ?_ (hR₀ R (by exact_mod_cast (by linarith : (R₀ : ℝ) ≤ R)))
    have hm := le_max_left θ 0
    split_ifs <;> gcongr
  refine ⟨hsum, hmain, ?_⟩
  refine EReal.ge_of_forall_gt_iff_ge.mp fun θ hθ => ?_
  obtain ⟨c, hc, h⟩ := hmain θ (EReal.coe_lt_coe_iff.mp hθ)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop (max ⌈c⌉ 1)] with R hR
  have hcR : c < (R : ℝ) := (Int.le_ceil c).trans_lt (by exact_mod_cast (max_lt_iff.mp hR).1)
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (max_lt_iff.mp hR).2
  have h1 := h R hcR
  have hlog : 0 < Real.log R := Real.log_pos hR1
  have hR0 : (0 : ℝ) < R := by linarith
  split_ifs with h4
  · rw [ite_eq_left h4, div_le_iff₀ (by positivity)] at h1
    have h2 : θ ≤ criticalCorrection d R * (R : ℝ) ^ 4 / Real.log R := by
      rwa [le_div_iff₀ hlog]
    have h3 := EReal.coe_le_coe_iff.mpr h2
    rwa [EReal.coe_div, EReal.coe_mul, EReal.coe_pow] at h3
  · rw [ite_eq_right h4, div_le_iff₀ (by positivity)] at h1
    exact_mod_cast h1

end WantedExt.Biology.RangeRSIRCriticalProbabilityWanted
