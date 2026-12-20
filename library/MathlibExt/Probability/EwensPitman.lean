/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Ewens–Pitman urn on allelic partitions

The two-parameter (Ewens–Pitman) Chinese restaurant process with parameters `0 ≤ α < 1` and
`θ > -α` grows a random partition of `{1, …, n}` one element at a time (Bercu and Favaro 2024,
Appendix A, citing Pitman 1995, Proposition 9). The first element starts a block. When
`n ≥ 1` elements form `K` blocks of sizes `n₁, …, n_K`, element `n + 1` starts a new block with
probability `(θ + α K) / (θ + n)` and joins block `j` with probability `(n_j - α) / (θ + n)`.
For `α = 0` and `θ > 0` this is the rule of the one-parameter Chinese restaurant process
(`MathlibExt.Biology.PopulationGenetics.ChineseRestaurant.crpStep`), or Hoppe's urn.

These probabilities depend on the blocks only through their sizes. We formalize the
corresponding chain on allelic partitions: from `π ⊢ k` it moves to `π + {1}` with probability
`(θ + α K) / (θ + k)`, and replaces one part `j` by `j + 1` with probability
`a_j (j - α) / (θ + k)`, where `a_j = π.parts.count j` and `K = π.parts.card` (`step`,
`stepKernel`). The law of its whole path (`law`) starts from the empty partition of `0` and is
built with the Ionescu-Tulcea theorem (`ProbabilityTheory.Kernel.trajMeasure`). Along a path `x`
we write `K_n = (x n).parts.card` for the number of parts of `x n` and
`K_{r,n} = (x n).parts.count r` for the number of its parts equal to `r`.

## Main definitions

* `step`: the transition probabilities of the urn on allelic partitions.
* `stepKernel`: the same transition as a Markov kernel.
* `law`: the law of the path of allelic partitions.
* `diversity`: Pitman's `α`-diversity `lim K_n / n^α` of a path.
* `blockFreq`: the constant `p_α(r) = α (1 - α)^{(r-1)} / r!` for blocks of size `r`.
* `centering`: the martingale-based centering `A_{r,n} / b_{r,n}` of `K_{r,n}`.

## References

* J. Pitman, *Exchangeable and partially exchangeable random partitions*, Probab. Theory Related
  Fields 102 (1995), 145–158, Proposition 9, as cited by Bercu and Favaro 2024, Appendix A.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Math. 1875 (2006), §3.3.
* B. Bercu and S. Favaro, *A martingale approach to Gaussian fluctuations and laws of iterated
  logarithm for Ewens–Pitman model*, Stochastic Process. Appl. 178 (2024), 104493; theorems and
  equations numbered as in arXiv:2404.07694v2.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter

namespace ProbabilityTheory.EwensPitman

/-- The partitions of `n` carry the discrete σ-algebra. -/
scoped instance instMeasurableSpacePartition (n : ℕ) : MeasurableSpace n.Partition := ⊤

-- Every set of partitions of `n` is measurable.
scoped instance (n : ℕ) : DiscreteMeasurableSpace n.Partition := ⟨fun _ ↦ trivial⟩

/-- One step of the **Ewens–Pitman urn** on allelic partitions, with parameters `α` and `θ`
(the sequential rule of Bercu and Favaro 2024, Appendix A, on block sizes): the probability of
moving from the partition `π` of `k`, with `K = π.parts.card` blocks of which
`π.parts.count j` have size `j`, to the partition `π'` of `k + 1`. The next element starts a
new block (target parts `1 ::ₘ π.parts`) with probability `(θ + α K) / (θ + k)` if `k ≥ 1`, and
with probability `1` if `k = 0`; it joins one of the `π.parts.count j` blocks of size `j`
(target parts `(j + 1) ::ₘ π.parts.erase j`) with probability
`π.parts.count j * (j - α) / (θ + k)`. For `0 ≤ α < 1` and `θ > -α` these numbers are
nonnegative and sum to one over the partitions `π'` of `k + 1` (`step_nonneg`, `sum_step`). -/
def step (α θ : ℝ) {k : ℕ} (π : k.Partition) (π' : (k + 1).Partition) : ℝ :=
  (if π'.parts = 1 ::ₘ π.parts then
      (if k = 0 then 1 else (θ + α * π.parts.card) / (θ + k)) else 0) +
    ∑ j ∈ π.parts.toFinset,
      if π'.parts = (j + 1) ::ₘ π.parts.erase j then
        π.parts.count j * (j - α) / (θ + k) else 0

-- For `α = 0` and `θ > 0` these are the transition probabilities `hoppeStep θ` of Hoppe's urn
-- (`Domains.Biology.PopulationGenetics.EwensPitman.step_zero_eq_hoppeStep`).

private lemma parts_ne_zero {k : ℕ} (hk : k ≠ 0) (π : k.Partition) : π.parts ≠ 0 := by
  intro h
  have hs := π.parts_sum
  rw [h, Multiset.sum_zero] at hs
  exact hk hs.symm

-- The transition probabilities are nonnegative for `0 ≤ α < 1` and `θ > -α`.
theorem step_nonneg {α θ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ) {k : ℕ}
    (π : k.Partition) (π' : (k + 1).Partition) : 0 ≤ step α θ π π' := by
  unfold step
  apply add_nonneg
  · split_ifs with h₁ h₂
    · exact zero_le_one
    · have hK : (1 : ℝ) ≤ π.parts.card := by
        exact_mod_cast Multiset.card_pos.mpr (parts_ne_zero h₂ π)
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₂
      apply div_nonneg <;> nlinarith
    · exact le_rfl
  · apply sum_nonneg
    intro j hj
    split_ifs
    · have hjπ := Multiset.mem_toFinset.mp hj
      have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast π.parts_pos hjπ
      have hjk : (j : ℝ) ≤ k := by exact_mod_cast π.le_of_mem_parts hjπ
      apply div_nonneg
      · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · linarith
    · exact le_rfl

private def addSingleton {k : ℕ} (π : k.Partition) : (k + 1).Partition :=
  ⟨1 ::ₘ π.parts, by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact Nat.zero_lt_one
    · exact π.parts_pos hi,
    by simp [π.parts_sum, Nat.add_comm]⟩

private def growPart {k : ℕ} (π : k.Partition) (j : ℕ) (hj : j ∈ π.parts) :
    (k + 1).Partition :=
  ⟨(j + 1) ::ₘ π.parts.erase j, by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · omega
    · exact π.parts_pos (Multiset.mem_of_mem_erase hi), by
    have hs := congrArg Multiset.sum (Multiset.cons_erase hj)
    simp only [Multiset.sum_cons, π.parts_sum] at hs ⊢
    omega⟩

private lemma sum_parts_indicator {m : ℕ} (q : m.Partition) (c : ℝ) :
    (∑ p : m.Partition, if p.parts = q.parts then c else 0) = c := by
  simp only [← Nat.Partition.ext_iff]
  simp

-- The transition probabilities from every partition of `k` sum to one.
theorem sum_step {α θ : ℝ} (hα₁ : α < 1) (hθ : -α < θ) {k : ℕ} (π : k.Partition) :
    ∑ π' : (k + 1).Partition, step α θ π π' = 1 := by
  classical
  unfold step
  rw [sum_add_distrib]
  have hn : (∑ p : (k + 1).Partition, if p.parts = 1 ::ₘ π.parts then
      (if k = 0 then (1 : ℝ) else (θ + α * π.parts.card) / (θ + k)) else 0) =
        if k = 0 then (1 : ℝ) else (θ + α * π.parts.card) / (θ + k) :=
    sum_parts_indicator (addSingleton π) _
  rw [hn, sum_comm]
  have hg : ∀ j ∈ π.parts.toFinset,
      (∑ p : (k + 1).Partition,
        if p.parts = (j + 1) ::ₘ π.parts.erase j then
          (π.parts.count j * (j - α) : ℝ) / (θ + k) else 0) =
        (π.parts.count j * (j - α) : ℝ) / (θ + k) := fun j hj ↦
    sum_parts_indicator (growPart π j (Multiset.mem_toFinset.mp hj)) _
  rw [sum_congr rfl hg]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hθk : θ + k ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hcount : ∑ j ∈ π.parts.toFinset, (π.parts.count j : ℝ) = π.parts.card := by
      exact_mod_cast Multiset.toFinset_sum_count_eq π.parts
    have hsize : ∑ j ∈ π.parts.toFinset, (π.parts.count j * j : ℝ) = k := by
      have hs : (∑ j ∈ π.parts.toFinset, π.parts.count j * j) = k := by
        simpa [nsmul_eq_mul] using (Finset.sum_multiset_count π.parts).symm.trans π.parts_sum
      exact_mod_cast hs
    simp only [hk.ne', ↓reduceIte]
    rw [← sum_div, ← add_div, div_eq_one_iff_eq hθk]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hcount, hsize]
    ring

-- The mean of a function of the parts after one step from a partition `π` of `k ≥ 1`: the new
-- block contributes `g (1 ::ₘ π.parts)`, and the growth of a block of size `j` contributes
-- `g ((j + 1) ::ₘ π.parts.erase j)`.
theorem sum_step_mul (α θ : ℝ) {k : ℕ} (hk : k ≠ 0) (π : k.Partition) (g : Multiset ℕ → ℝ) :
    ∑ π' : (k + 1).Partition, step α θ π π' * g π'.parts =
      (θ + α * π.parts.card) / (θ + k) * g (1 ::ₘ π.parts) +
        ∑ j ∈ π.parts.toFinset, π.parts.count j * (j - α) / (θ + k) *
          g ((j + 1) ::ₘ π.parts.erase j) := by
  simp only [step, hk, ↓reduceIte, add_mul, sum_add_distrib, sum_mul]
  congr 1
  · rw [Finset.sum_eq_single (addSingleton π)]
    · simp [addSingleton]
    · intro b _ hb
      split_ifs with h
      · exact absurd (Nat.Partition.ext (by simpa [addSingleton] using h)) hb
      · exact zero_mul _
    · simp
  · rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single (growPart π j (Multiset.mem_toFinset.mp hj))]
    · simp [growPart]
    · intro b _ hb
      split_ifs with h
      · exact absurd (Nat.Partition.ext (by simpa [growPart] using h)) hb
      · exact zero_mul _
    · simp

/-- One step of the **Ewens–Pitman urn** as a Markov kernel from the partitions of `k` to the
partitions of `k + 1`, for `0 ≤ α < 1` and `θ > -α`: from `π` it puts mass `step α θ π π'` on
each partition `π'` of `k + 1`. -/
def stepKernel (α θ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ) (k : ℕ) :
    Kernel k.Partition (k + 1).Partition :=
  Kernel.ofFunOfCountable fun π ↦
    (PMF.ofFintype (fun π' ↦ ENNReal.ofReal (step α θ π π')) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun π' _ ↦ step_nonneg hα₀ hα₁ hθ π π',
        sum_step hα₁ hθ π, ENNReal.ofReal_one])).toMeasure

instance (α θ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ) (k : ℕ) :
    IsMarkovKernel (stepKernel α θ hα₀ hα₁ hθ k) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

-- The mass that one step from `π` puts on `π'`.
theorem stepKernel_apply_singleton (α θ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ)
    {k : ℕ} (π : k.Partition) (π' : (k + 1).Partition) :
    stepKernel α θ hα₀ hα₁ hθ k π {π'} = ENNReal.ofReal (step α θ π π') := by
  change (PMF.ofFintype _ _).toMeasure {π'} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply]

/-- The **Ewens–Pitman urn** with parameters `0 ≤ α < 1` and `θ > -α`: the law of its path
`x = (x n)_{n ∈ ℕ}` of allelic partitions, `x n` a partition of `n`, started from the empty
partition of `0` and moved by `stepKernel` at every step (`Kernel.trajMeasure`). Along a path
`x` we write `K_n = (x n).parts.card` and `K_{r,n} = (x n).parts.count r`. -/
def law (α θ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ) :
    Measure ((n : ℕ) → n.Partition) :=
  Kernel.trajMeasure (X := fun n ↦ n.Partition) (Measure.dirac default) fun k ↦
    (stepKernel α θ hα₀ hα₁ hθ k).comap (fun x ↦ x ⟨k, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _)

instance (α θ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ) :
    IsProbabilityMeasure (law α θ hα₀ hα₁ hθ) := by
  unfold law
  infer_instance

-- `K_n` and `K_{r,n}` are the numbers of blocks, and of blocks of size `r`, of the partition of
-- `{1, …, n}` grown one element at a time by the rule in the module docstring, whose law is the
-- Ewens–Pitman law (1) of Bercu and Favaro 2024 (Pitman 1995, Proposition 9, as cited in their
-- Appendix A): only the block sizes enter that rule, and they move by `step`. This
-- identification is not proved here.

/-- **Pitman's `α`-diversity** of a path `x` of allelic partitions: the limit of
`K_n / n^α = (x n).parts.card / n^α` as `n → ∞` (Pitman 2006, §3.3; the random variable
`S_{α,θ}` of Bercu and Favaro 2024, (6)). Where the sequence has no limit, `limUnder` returns
an unspecified real number (`Classical.epsilon`), so the value is meaningful only where the limit
exists. -/
def diversity (α : ℝ) (x : (n : ℕ) → n.Partition) : ℝ :=
  limUnder atTop fun n : ℕ ↦ ((x n).parts.card : ℝ) / (n : ℝ) ^ α

/-- The constant `p_α(r) = α (1 - α)^{(r-1)} / r!` for blocks of size `r ≥ 1` (Pitman 2006,
§3.3; Bercu and Favaro 2024, (8)), where `x^{(m)} = x (x + 1) ⋯ (x + m - 1)` is the rising
factorial (`ascPochhammer`). The subtraction `r - 1` is truncated, so `r = 0` gives `α`, a
value with no meaning here. -/
def blockFreq (α : ℝ) (r : ℕ) : ℝ :=
  α * (ascPochhammer ℝ (r - 1)).eval (1 - α) / r.factorial

-- By Pitman 2006, Lemma 3.11, and Bercu and Favaro 2024, Theorem 3.1, `K_{r,n} / n^α` tends to
-- `p_α(r)` times the `α`-diversity almost surely under the Ewens–Pitman law; this is part of the
-- deferred theorem in `WantedExt.Probability.EwensPitmanWanted`.

/-- The **martingale-based centering** `A_{r,n} / b_{r,n}` of `K_{r,n}`, the number of blocks of
size `r ≥ 1` after `n` draws along the path `x` (Bercu and Favaro 2024, (71)–(73) and
(80)–(82)), where `b_{r,m} = ∏_{k=r}^{m-1} (k + θ) / (k - r + θ + α)` and
`A_{r,n} = ∑_{k=1}^{n-1} b_{r,k+1} p_{r,k}`, with `p_{1,k} = (θ + α K_k) / (k + θ)` and
`p_{r,k} = (r - 1 - α) K_{r-1,k} / (k + θ)` for `r ≥ 2`. -/
def centering (α θ : ℝ) (r : ℕ) (x : (n : ℕ) → n.Partition) (n : ℕ) : ℝ :=
  let b : ℕ → ℝ := fun m ↦ ∏ k ∈ Finset.Ico r m, ((k : ℝ) + θ) / ((k : ℝ) - r + θ + α)
  let p : ℕ → ℝ := fun k ↦
    if r = 1 then (θ + α * (x k).parts.card) / (k + θ)
    else (r - 1 - α) * (x k).parts.count (r - 1) / (k + θ)
  (∑ k ∈ Finset.Ico 1 n, b (k + 1) * p k) / b n

-- Under the Ewens–Pitman law, `p_{r,k}` is the conditional probability, given the first `k`
-- draws, that draw `k + 1` creates a block of size `r` (Bercu and Favaro 2024, Appendix A), and
-- by Bercu and Favaro 2024, §3, `b_{r,n} K_{r,n} - A_{r,n}` is a martingale for `0 < α < 1` and
-- `θ > -α`; neither is proved here. `MathlibExtTest.Probability.EwensPitman` checks the
-- one-step conditional mean of `K_{r,n}` under `step` and the recursion of `centering`.
-- Bercu and Favaro also write `b_{r,n}` in closed form as `(θ + 1)^{(n-1)} / (α + θ)^{(n-r)}`,
-- which is `(θ + 1)^{(r-1)}` times the product above when `r ≥ 2`. The centering
-- `A_{r,n} / b_{r,n}`, and with it every statement about `K_{r,n}` that uses it, is the same
-- for every constant multiple of `b_{r,·}`.

end ProbabilityTheory.EwensPitman
