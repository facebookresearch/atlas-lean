/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.RandomSignCube
public import MathlibExt.Probability.Statistics.FiniteMixtureEM
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Filter.Extr
import Domains.Biology.StatisticalGenetics.LanderGreenTransitionKroneckerStochastic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time-delay Boolean networks

A prerequisite for a specified next bit only has to hold when the output takes that value.
For two inputs, index each signed disjunction and target polarity by the unique triple it
excludes. With noise, the same triple indexes a face of the simplex of true cell frequencies.
`pScores` uses observed-data maximum likelihood on that face. An `emStep` maximizes a different
objective, the exponentiated expected complete-data log-likelihood.

## References

* T.-H. Chueh, H. H.-S. Lu, *Inference of biological pathway from gene expression profiles
  by time delay boolean networks*, PLoS ONE 7(8) (2012) e42095, Identification Algorithm
  with Noisy Array, Equations (1)–(5) and Tables 1–5,
  <https://doi.org/10.1371/journal.pone.0042095>, PMCID PMC3432056 (not read; unverified).
  The nonmaximizing fixed point is checked here.
-/

@[expose] public noncomputable section

namespace Domains.Biology.SystemsBiology.TimeDelayBoolean

open BooleanCube Finset ProbabilityTheory.FiniteMixtureEM MathlibExt.Probability.FiniteDist

/-- Two input bits at the current time followed by the target bit at the next time. -/
abbrev Cell := BoolCube 3

/-- Unrestricted real parameters `(p, q)`. The probability model requires `p ∈ [0,1]` for
independent flips and `IsDist q` for the true triple distribution. -/
abbrev Parameters := ℝ × (Cell → ℝ)

/-- Parameters with `p ∈ [0,1]`, `IsDist q` and `q f = 0` for the forbidden true triple `f`. -/
def face (f : Cell) : Set Parameters :=
  (Set.Icc (0 : ℝ) 1 ×ˢ {q | IsDist q}) ∩ {a | a.2 f = 0}

/-- True weight `q i` times the bit-flip kernel from `i` to `j`. For `p ∈ [0,1]` and
`IsDist q` this is the joint mass of true cell `i` and observed cell `j`. -/
def joint (a : Parameters) (i j : Cell) := a.2 i * bitFlipMass a.1 i j

/-- For arbitrary real parameters the kernel multiplying `q i` has a factor `p` at each
disagreement between `i` and `j`, and `1-p` at each agreement. -/
theorem joint_eq (a : Parameters) (i j : Cell) :
    joint a i j = a.2 i * (a.1 ^ hammingDist i j * (1 - a.1) ^ (3 - hammingDist i j)) := by
  open WantedExt.Biology.StatisticalGenetics.LanderGreenWanted in
    exact congrArg (fun z : ℝ => a.2 i * z) ((transition_kronecker_stochastic 3 a.1).1 i j).symm

/-- For arbitrary real parameters, summing the joint weights over `j` returns `q i`. -/
theorem sum_joint (a : Parameters) (i : Cell) : ∑ j, joint a i j = a.2 i := by
  unfold joint
  rw [← mul_sum, sum_bitFlipMass, mul_one]

/-- The eight-by-eight joint table is a probability distribution whenever `p ∈ [0,1]`
and `q` is a probability vector. -/
theorem joint_dist (a : Parameters) (hp : a.1 ∈ Set.Icc (0 : ℝ) 1) (hq : IsDist a.2) :
    IsDist (fun c : Cell × Cell => joint a c.1 c.2) := by
  constructor
  · rintro ⟨i, j⟩
    change 0 ≤ joint a i j
    rw [joint_eq]
    exact mul_nonneg (hq.1 i) (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _))
  · rw [Fintype.sum_prod_type]
    simp only [sum_joint, hq.2]

/-- Nonnegativity of the joint weights on the constrained parameter space. -/
theorem joint_nonneg {f : Cell} {a : Parameters} (ha : a ∈ face f) (i j : Cell) :
    0 ≤ joint a i j :=
  (joint_dist a ha.1.1 ha.1.2).1 (i, j)

/-- If `q i > 0`, the quotient by the row sum equals the Hamming kernel. For `p ∈ [0,1]`
and `IsDist q` it is the conditional probability of observing `j` given true cell `i`. -/
theorem conditional_flip {a : Parameters} {i : Cell} (hi : 0 < a.2 i) (j : Cell) :
    joint a i j / (∑ k, joint a i k) =
      a.1 ^ hammingDist i j * (1 - a.1) ^ (3 - hammingDist i j) := by
  rw [sum_joint, div_eq_iff hi.ne', joint_eq, mul_comm]

/-- Sum of the joint weights in column `j`. For `p ∈ [0,1]` and `IsDist q` this is the
observed marginal mass at `j`. -/
def observed (a : Parameters) (j : Cell) := ∑ i, joint a i j

/-- Product of observed column sums. For `p ∈ [0,1]` and `IsDist q` this is the likelihood
of the ordered sample of independent noisy triples. -/
def likelihood {N : ℕ} (y : Fin N → Cell) (a : Parameters) := ∏ k, observed a (y k)

/-- The possible `p`-scores are the flip rates of all likelihood maximizers over the whole
face `IsDist q`, `q f = 0`, `0 ≤ p ≤ 1`, including both endpoints of the rate interval.
No uniqueness or convergence of an iteration is assumed. -/
def pScores {N : ℕ} (y : Fin N → Cell) (f : Cell) : Set ℝ :=
  {p | ∃ a ∈ face f, a.1 = p ∧ IsMaxOn (likelihood y) (face f) a}

/-- Joint weight divided by the observed marginal at `j`, with zero returned for a zero
column sum. For `p ∈ [0,1]`, `IsDist q` and a positive marginal, this is the posterior
probability of true cell `i` given observation `j`. -/
def posterior (a : Parameters) (j i : Cell) := responsibility (fun j i => joint a i j) j i

/-- The observed count `d` times the normalized weight for `i`. For `p ∈ [0,1]` and
`IsDist q` this is the E-step imputation when the column-count event has positive mass. -/
def imputed (a : Parameters) (j : Cell) (d : ℕ) (i : Cell) := d * posterior a j i

/-- Product of candidate weights at `b` raised to the normalized weights at `a`. For
probability parameters (`p ∈ [0,1]`, `IsDist q`) with positive likelihood at `a` this is
the exponentiated EM objective. A zero exponent contributes one even at zero mass. -/
def surrogate {N : ℕ} (y : Fin N → Cell) (a b : Parameters) :=
  ∏ k, ∏ i, joint b i (y k) ^ posterior a (y k) i

/-- An exact constrained EM step starts from a feasible fit of positive likelihood and
chooses a feasible maximizer of the exponentiated EM objective. -/
def emStep {N : ℕ} (y : Fin N → Cell) (f : Cell) (a b : Parameters) : Prop :=
  a ∈ face f ∧ 0 < likelihood y a ∧ b ∈ face f ∧ IsMaxOn (surrogate y a) (face f) b

private lemma compact_face (f : Cell) : IsCompact (face f) := by
  have compact : IsCompact {q : Cell → ℝ | IsDist q} := by
    refine (isCompact_Icc (a := (0 : Cell → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    · intro q hq
      exact ⟨hq.1, fun i => (single_le_sum (fun j _ => hq.1 j) (mem_univ i)).trans_eq hq.2⟩
  apply (isCompact_Icc.prod compact).inter_right
  exact isClosed_eq (by fun_prop) continuous_const

private lemma continuous_joint (i j : Cell) : Continuous (fun a => joint a i j) := by
  simp only [joint_eq]
  fun_prop

/-- Every zero-cell hypothesis has a maximum likelihood fit, including for an empty sample. -/
theorem pScores_nonempty {N : ℕ} (y : Fin N → Cell) (f : Cell) : (pScores y f).Nonempty := by
  let c : Cell := fun i => !(f i)
  have hne : f ≠ c := by
    intro h
    have e := congrFun h 0
    simp [c] at e
  have ne : (face f).Nonempty := by
    refine ⟨(0, fun i => if i = c then 1 else 0), ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩, ?_⟩
    · intro i; dsimp; split <;> norm_num
    · simp
    · simp [hne]
  have hcont : Continuous (likelihood y) := by
    unfold likelihood observed
    exact continuous_finsetProd _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_joint _ _
  obtain ⟨a, ha, hm⟩ := (compact_face f).exists_isMaxOn ne hcont.continuousOn
  exact ⟨a.1, a, ha, rfl, hm⟩

/-- Every feasible starting point of positive likelihood admits an EM step. -/
theorem exists_emStep {N : ℕ} {y : Fin N → Cell} {f : Cell} {a : Parameters}
    (ha : a ∈ face f) (hl : 0 < likelihood y a) : ∃ b, emStep y f a b := by
  have hcont : Continuous (surrogate y a) := by
    unfold surrogate
    refine continuous_finsetProd _ fun k _ => continuous_finsetProd _ fun i _ => ?_
    exact (continuous_joint i (y k)).rpow_const fun _ => Or.inr
      (responsibility_nonneg (fun j i => joint_nonneg ha i j) (y k) i)
  obtain ⟨b, hb, hm⟩ := (compact_face f).exists_isMaxOn ⟨a, ha⟩ hcont.continuousOn
  exact ⟨b, ha, hl, hb, hm⟩

/-- Each constrained EM step weakly increases the observed-data likelihood. -/
theorem likelihood_mono {N : ℕ} {y : Fin N → Cell} {f : Cell} {a b : Parameters}
    (h : emStep y f a b) : likelihood y a ≤ likelihood y b := by
  have hm := isMaxOn_iff.mp h.2.2.2 a h.1
  simpa only [mul_one, likelihood, observed] using prod_sum_mul_le_of_surrogate_le
    (w := fun k i => joint a i (y k)) (w' := fun k i => joint b i (y k)) (P := 1) (P' := 1)
    (fun _ _ => joint_nonneg h.1 _ _) (fun _ _ => joint_nonneg h.2.2.1 _ _)
    zero_le_one (by simpa only [mul_one, surrogate, posterior, responsibility_apply] using hm)

/-- An exact EM step need not find a `p`-score. With `001` forbidden and a single `000`
observation, equal true mass at `000` and `111` with flip rate `1/2` is an EM fixed point.
No fit with that flip rate maximizes the observed likelihood. -/
theorem suboptimal_fixed_point :
    let z : Cell := fun _ => false
    let o : Cell := fun _ => true
    let f : Cell := ![false, false, true]
    let y : Fin 1 → Cell := fun _ => z
    let a : Parameters := (1 / 2, fun i => (if i = z then 1 / 2 else 0) +
      (if i = o then 1 / 2 else 0))
    emStep y f a a ∧ 1 / 2 ∉ pScores y f := by
  intro z o f y a
  have hzo : z ≠ o := by decide
  have hfz : f ≠ z := by decide
  have hfo : f ≠ o := by decide
  have ha : a ∈ face f := by
    refine ⟨⟨by norm_num [a], fun i => ?_, ?_⟩, ?_⟩
    · dsimp [a]; split_ifs <;> norm_num
    · norm_num [a, sum_add_distrib]
    · simp [a, hfz, hfo]
  have flat (b : Parameters) (hb : b ∈ face f) (h : b.1 = 1 / 2) : observed b z = 1 / 8 := by
    have e (i : Cell) : bitFlipMass b.1 i z = 1 / 8 := by
      norm_num [bitFlipMass, h]
    unfold observed joint
    simp_rw [e]
    rw [← sum_mul, hb.1.2.2, one_mul]
  have pa (i : Cell) : posterior a z i = a.2 i := by
    rw [posterior, responsibility_apply]
    change joint a i z / observed a z = _
    rw [flat a ha rfl, joint]
    have h : bitFlipMass a.1 i z = 1 / 8 := by norm_num [bitFlipMass, a]
    rw [h]
    ring
  have aux (b : Parameters) (hb : b ∈ face f) :
      surrogate y a b ^ 2 = b.2 z * b.2 o * (b.1 * (1 - b.1)) ^ 3 := by
    let term := fun i => joint b i z ^ posterior a z i
    have pair : ∏ i, term i = term z * term o := by
      rw [← prod_pair hzo]
      symm
      apply prod_subset (subset_univ _)
      intro i _ hi
      simp only [mem_insert, mem_singleton, not_or] at hi
      unfold term
      rw [pa]
      simp [a, hi.1, hi.2]
    have pz : posterior a z z = 1 / 2 := by rw [pa]; simp [a, hzo]
    have po : posterior a z o = 1 / 2 := by rw [pa]; simp [a, hzo.symm]
    rw [surrogate, Fintype.prod_unique]
    change (∏ i, term i) ^ 2 = _
    rw [pair, mul_pow]
    unfold term
    rw [pz, po, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (joint_nonneg hb z z), Real.sq_sqrt (joint_nonneg hb o z)]
    simp [joint, bitFlipMass, z, o]
    ring
  constructor
  · refine ⟨ha, ?_, ha, isMaxOn_iff.mpr ?_⟩
    · rw [likelihood, Fintype.prod_unique]
      change 0 < observed a z
      rw [flat a ha rfl]
      norm_num
    intro b hb
    have nonneg : 0 ≤ surrogate y a a := prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
      Real.rpow_nonneg (joint_nonneg ha _ _) _
    apply le_of_sq_le_sq _ nonneg
    rw [aux b hb, aux a ha]
    have ht : b.2 z + b.2 o ≤ 1 := by
      rw [← sum_pair hzo]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hb.1.2.1 i)).trans_eq
        hb.1.2.2
    have hq : b.2 z * b.2 o ≤ 1 / 4 := by
      nlinarith [sq_nonneg (b.2 z - b.2 o), hb.1.2.1 z, hb.1.2.1 o]
    have hp : b.1 * (1 - b.1) ≤ 1 / 4 := by nlinarith [sq_nonneg (b.1 - 1 / 2)]
    have hp0 := mul_nonneg hb.1.1.1 (sub_nonneg.mpr hb.1.1.2)
    exact (mul_le_mul hq (pow_le_pow_left₀ hp0 hp 3) (pow_nonneg hp0 _) (by norm_num)).trans
      (by norm_num [a, hzo, hzo.symm])
  · rintro ⟨b, hb, hhalf, hm⟩
    let c : Parameters := (0, fun i => if i = z then 1 else 0)
    have hc : c ∈ face f := by
      refine ⟨⟨by norm_num [c], fun i => ?_, by simp [c]⟩, by simp [c, hfz]⟩
      dsimp [c]; split <;> norm_num
    have h := isMaxOn_iff.mp hm c hc
    rw [likelihood, likelihood, Fintype.prod_unique, Fintype.prod_unique] at h
    change observed c z ≤ observed b z at h
    rw [flat b hb hhalf] at h
    have val : observed c z = 1 := by
      unfold observed
      rw [sum_eq_single z]
      · simp [joint, bitFlipMass, c]
      · intro i _ hi; simp [joint, c, hi]
      · simp
    rw [val] at h
    norm_num at h

end Domains.Biology.SystemsBiology.TimeDelayBoolean
