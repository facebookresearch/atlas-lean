/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval
import CSLibExt.MachineLearning.Sequence.HiddenMarkov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import MathlibExt.Probability.MarkovChain.InhomogeneousForwardBackward

/-!
# Inheritance distribution and the expected cross value

A genotype matrix records, for each of $N$ biallelic loci of a diploid individual, whether the
allele on each of its two haplotypes is desirable. Which haplotype a gamete copies at each locus is
an inheritance vector $J \in \{0, 1\}^N$. Along the chromosome, $J$ is a two-state Markov chain
that starts at $0$ with probability $\alpha_0$ and switches between consecutive loci $k$ and $k + 1$
with probability $r_k$, the recombination frequency. Crossing two parents and letting their child
form a gamete gives a gamete $g^3$ of the next generation. The expected number of desirable alleles
in $g^3$ is the expected cross value (ECV) of Ahadi, Balasundaram, Borrero and Chen; it is an
explicit quadratic function of the marginal transmission probabilities and is linear in the
parents' genotype matrices.

## Main definitions

* `GenotypeMatrix N`: the $N \times 2$ matrices with entries in $\{0, 1\}$.
* `gamete L J`: the gamete $g_i = L_{i, J_i}$ of a genotype matrix $L$ under an inheritance
  vector $J$.
* `inheritanceDist r α₀`: the inheritance distribution $\mathcal I(r, \alpha_0)$ on
  $\{0, 1\}^{n+1}$.
* `phi r`: the recursion $\varphi_0(r) = 0$, $\varphi_{k+1}(r) = r_k + (1 - 2 r_k)\varphi_k(r)$.
* `crossGamete L₁ L₂ J₁ J₂ J₃`: the gamete $g^3$ formed by the child of a cross.
* `expectedCrossValue L₁ L₂ r α₀`: the expected cross value, the mean of $\sum_i g^3_i$ under
  three independent inheritance vectors with law $\mathcal I(r, \alpha_0)$.
* `predictedCrossValue L₁ L₂ r α₀`: the probability that $g^3$ carries only desirable alleles.

## Main results

* `inheritanceDist_spec`: a random vector with law $\mathcal I(r, \alpha_0)$ meets the conditions
  that define the inheritance distribution in the source.
* `inheritanceDist_marginal` (Proposition 1 of the source): the marginal law of each $J_i$.
* `inheritanceDist_marginal_half` (Corollary 1): for $\alpha_0 = 1/2$, every $J_i$ is uniform on
  $\{0, 1\}$, whatever $r$.
* `crossValues_of_iIndepFun`: for independent random vectors with law
  $\mathcal I(r, \alpha_0)$, the mean of $\sum_i g^3_i$ is the expected cross value and the
  probability that $g^3$ carries only desirable alleles is the predicted cross value.
* `expectedCrossValue_eq` (Remark 1) and `expectedCrossValue_half` (Theorem 1): the closed forms
  of the expected cross value.

## Implementation notes

* Loci are numbered $0, \dots, n$, so that there are $N = n + 1$ of them, and the columns of a
  genotype matrix are numbered $0$ and $1$; the source numbers both from $1$. Alleles and
  inheritance indicators take values in `Fin 2`, read as the real numbers $0$ and $1$ in sums.
* The source states the inheritance distribution through the conditions
  $\Pr(J_1 = 0) = \alpha_0$, $\Pr(J_i = J_{i-1}) = 1 - r_{i-1}$ and
  $\Pr(J_i = 1 - J_{i-1}) = r_{i-1}$. `inheritanceDist` is the law of the Markov chain with these
  initial and switching probabilities, and `inheritanceDist_spec` shows that it meets them.
* The source takes $r \in [0, 0.5]^{N-1}$; here $r \in [0, 1]^n$, the range on which the
  switching probabilities make sense.
* The mass of a vector under `inheritanceDist` is the path weight
  (`MathlibExt.Probability.InhomogeneousPathSums.pathWeight`) of the time-inhomogeneous chain on
  $\{0, 1\}$ with initial weights $\alpha_0, 1 - \alpha_0$ and step weights $1 - r_k$ for staying
  and $r_k$ for switching; the marginals of Proposition 1 come from its forward–backward
  decomposition (`sum_ite_pathWeight_mul`).
* `expectedCrossValue` integrates against the product of three copies of $\mathcal I(r, \alpha_0)$;
  `crossValues_of_iIndepFun` identifies it with the mean for any triple of
  independent random vectors with that law, as the source defines it.
* Two auxiliary theorems: `inheritanceDist_ne_zero_coord`, that $\varphi_i(r)$ is the probability
  that $J_i \ne J_0$, that is, of an odd number of switches before locus $i$; and
  `integral_crossGamete_apply`, the mean of one allele of $g^3$, from which
  `expectedCrossValue_eq` follows by summing over the loci.

## References

* [P. Ahadi, B. Balasundaram, J. S. Borrero and C. Chen, *Development and optimization of expected
  cross value for mate selection problems*][ahadi2024development]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval MathlibExt.Probability.InhomogeneousPathSums
open scoped ENNReal

namespace Domains.Biology.StatisticalGenetics.ExpectedCrossValue

variable {n N : ℕ}

/-! ### Genotype matrices and gametes -/

/-- **Genotype matrix.** For $N$ biallelic loci, a genotype matrix is an $N \times 2$ matrix $L$
with entries in $\{0, 1\}$, whose rows are the loci $i \in \{0, \dots, N - 1\}$ and whose columns
$j \in \{0, 1\}$ are the two haplotypes of an individual, column $0$ received from its first parent
and column $1$ from its second: $L_{i,j} = 1$ when the allele at locus $i$ of haplotype $j$ is
desirable, and $L_{i,j} = 0$ otherwise.

Source: [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross
value for mate selection problems* (Definition 1, (1))][ahadi2024development], which numbers the
loci and the parents from $1$. -/
abbrev GenotypeMatrix (N : ℕ) : Type := Matrix (Fin N) (Fin 2) (Fin 2)

/-- **Gamete function.** For a genotype matrix $L$ over $N$ loci and an inheritance vector
$J \in \{0, 1\}^N$, the gamete $\mathrm{gam}(L, J) \in \{0, 1\}^N$ copies at each locus $i$ the
entry of the column $J_i$: $\mathrm{gam}(L, J)_i = L_{i, J_i}$, that is $L_{i,0}$ when $J_i = 0$
and $L_{i,1}$ when $J_i = 1$.

Source: Y. Han, J. N. Cameron, L. Wang and W. D. Beavis, *The predicted cross value for genetic
introgression of multiple alleles*, Genetics 205 (2017) 1409–1423 (Definition 0.1)
(not read; unverified); [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of
expected cross value for mate selection problems* (Definition 3, (10))][ahadi2024development],
which numbers the loci and the columns from $1$. -/
def gamete (L : GenotypeMatrix N) (J : Fin N → Fin 2) : Fin N → Fin 2 := fun i => L i (J i)

@[simp]
theorem gamete_apply (L : GenotypeMatrix N) (J : Fin N → Fin 2) (i : Fin N) :
    gamete L J i = L i (J i) := rfl

-- The source's arithmetic form of the gamete function: `g_i = L_{i,0} (1 - J_i) + L_{i,1} J_i`.
theorem gamete_apply_eq (L : GenotypeMatrix N) (J : Fin N → Fin 2) (i : Fin N) :
    (gamete L J i : ℝ) = (L i 0 : ℝ) * (1 - (J i : ℝ)) + (L i 1 : ℝ) * (J i : ℝ) := by
  rw [gamete_apply]
  generalize J i = a
  fin_cases a <;> simp

/-- **Gamete of the child of a cross.** For parents with genotype matrices $L^1, L^2$ over $N$
loci and inheritance vectors $J^1, J^2, J^3 \in \{0, 1\}^N$, write $\mathrm{gam}(L, J)$ for the
gamete of a genotype matrix $L$ under an inheritance vector $J$, whose entry at locus $i$ is
$L_{i, J_i}$. The child has the genotype matrix $[g^1, g^2]$ whose columns are the parents'
gametes $g^1 = \mathrm{gam}(L^1, J^1)$ and $g^2 = \mathrm{gam}(L^2, J^2)$, and its gamete is
$g^3 = \mathrm{gam}([g^1, g^2], J^3)$: at each locus $i$, $g^3_i = g^1_i$ when $J^3_i = 0$ and
$g^3_i = g^2_i$ when $J^3_i = 1$.

Source: [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross
value for mate selection problems* (after Definition 3, (11))][ahadi2024development], which
numbers the loci from $1$. -/
def crossGamete (L₁ L₂ : GenotypeMatrix N) (J₁ J₂ J₃ : Fin N → Fin 2) : Fin N → Fin 2 :=
  gamete (Matrix.of fun i => ![gamete L₁ J₁ i, gamete L₂ J₂ i]) J₃

theorem crossGamete_apply (L₁ L₂ : GenotypeMatrix N) (J₁ J₂ J₃ : Fin N → Fin 2) (i : Fin N) :
    crossGamete L₁ L₂ J₁ J₂ J₃ i = if J₃ i = 0 then L₁ i (J₁ i) else L₂ i (J₂ i) := by
  unfold crossGamete
  rw [gamete_apply]
  generalize J₃ i = a
  fin_cases a <;> simp

/-! ### The inheritance distribution -/

/-! The weight of an inheritance vector is the path weight of a time-inhomogeneous chain on
`Fin 2`, with initial weights `α₀`, `1 - α₀` and, at step `t`, weight `1 - r_t` for staying and
`r_t` for switching. The steps after the last locus, which no weight uses, stay with weight `1`. -/

/-- The recombination frequencies, extended by `0` past the last locus. -/
private noncomputable def extendR (r : Fin n → ℝ) (t : ℕ) : ℝ :=
  if h : t < n then r ⟨t, h⟩ else 0

/-- The initial weights `α₀` of `0` and `1 - α₀` of `1`. -/
private noncomputable def initW (α₀ : ℝ) (a : Fin 2) : ℝ := if a = 0 then α₀ else 1 - α₀

/-- The weights of the step from locus `t` to locus `t + 1`. -/
private noncomputable def stepW (r : Fin n → ℝ) (t : ℕ) (a b : Fin 2) : ℝ :=
  if b = a then 1 - extendR r t else extendR r t

/-- The weight of an inheritance vector for arbitrary real parameters. -/
private noncomputable def wt (r : Fin n → ℝ) (α₀ : ℝ) (j : Fin (n + 1) → Fin 2) : ℝ :=
  pathWeight (initW α₀) (stepW r) n j

private theorem wt_apply (r : Fin n → ℝ) (α₀ : ℝ) (j : Fin (n + 1) → Fin 2) :
    wt r α₀ j = (if j 0 = 0 then α₀ else 1 - α₀) *
      ∏ k : Fin n, if j k.succ = j k.castSucc then 1 - r k else r k := by
  simp only [wt, pathWeight, initW, stepW, extendR, Fin.is_lt, ↓reduceDIte, Fin.eta]

private theorem wt_nonneg {r : Fin n → ℝ} {α₀ : ℝ} (hr₀ : ∀ k, 0 ≤ r k) (hr₁ : ∀ k, r k ≤ 1)
    (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1) (j : Fin (n + 1) → Fin 2) : 0 ≤ wt r α₀ j := by
  rw [wt_apply]
  refine mul_nonneg ?_ (Finset.prod_nonneg fun k _ => ?_)
  · split_ifs <;> linarith
  · split_ifs <;> linarith [hr₀ k, hr₁ k]

/-- The weight of a vector extended by one locus: the weight of the shorter vector times the
switching weight of the last step. -/
private theorem wt_snoc (r : Fin (n + 1) → ℝ) (α₀ : ℝ) (j : Fin (n + 1) → Fin 2) (b : Fin 2) :
    wt r α₀ (Fin.snoc j b : Fin (n + 2) → Fin 2) = wt (fun k => r k.castSucc) α₀ j *
      (if b = j (Fin.last n) then 1 - r (Fin.last n) else r (Fin.last n)) := by
  rw [wt_apply, wt_apply, Fin.prod_univ_castSucc, ← Fin.castSucc_zero, Fin.snoc_castSucc, mul_assoc]
  simp only [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]

private theorem sum_switch (ρ : ℝ) (a : Fin 2) :
    ∑ b : Fin 2, (if b = a then 1 - ρ else ρ) = 1 := by
  fin_cases a <;> simp [Fin.sum_univ_two]

private theorem sum_stepW (r : Fin n → ℝ) (t : ℕ) (a : Fin 2) : ∑ b, stepW r t a b = 1 :=
  sum_switch _ a

/-- The forward vector of the chain sums to `1` at every step. -/
private theorem sum_forwardVec (r : Fin n → ℝ) (α₀ : ℝ) :
    ∀ t : ℕ, ∑ s, forwardVec (initW α₀) (stepW r) t s = 1
  | 0 => by simp [forwardVec, initW, Fin.sum_univ_two]
  | t + 1 => by
    simp only [forwardVec]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_stepW, mul_one]
    exact sum_forwardVec r α₀ t

/-- The weights sum to `1`, whatever the real parameters. -/
private theorem sum_wt (r : Fin n → ℝ) (α₀ : ℝ) : ∑ j, wt r α₀ j = 1 := by
  have h := sum_pathWeight_mul (initW α₀) (stepW r) n fun _ => (1 : ℝ)
  simp only [mul_one] at h
  exact h.trans (sum_forwardVec r α₀ n)

/-- **Inheritance distribution.** For $n + 1$ loci $0, \dots, n$, recombination frequencies
$r = (r_0, \dots, r_{n-1}) \in [0, 1]^n$ and $\alpha_0 \in [0, 1]$, the inheritance distribution
$\mathcal I(r, \alpha_0)$ is the probability mass function on $\{0, 1\}^{n+1}$ that gives the
vector $j$ the mass

$$\mathcal I(r, \alpha_0)(j) = a(j_0) \prod_{k=0}^{n-1} s_k(j_k, j_{k+1}),$$

where $a(0) = \alpha_0$, $a(1) = 1 - \alpha_0$, $s_k(x, y) = 1 - r_k$ when $y = x$ and
$s_k(x, y) = r_k$ when $y \ne x$. It is the law of the two-state Markov chain $J$ along the loci
that starts with $J_0 = 0$ with probability $\alpha_0$ and switches value between loci $k$ and
$k + 1$ with probability $r_k$; $J_i = 0$ means that locus $i$ of a gamete is copied from the first
column of the genotype matrix, and $J_i = 1$ from the second.

Source: introduced here, for the inheritance distribution of Y. Han, J. N. Cameron, L. Wang and
W. D. Beavis, *The predicted cross value for genetic introgression of multiple alleles*, Genetics
205 (2017) 1409–1423 (Definition 0.2, (1), (2)) (not read; unverified), which fixes
$\alpha_0 = 1/2$, and of [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of
expected cross value for mate selection problems* (Definition 2, (3), (4))][ahadi2024development],
which is stated there for $r \in [0, 0.5]^{N-1}$ through the conditions $\Pr(J_1 = 0) = \alpha_0$,
$\Pr(J_i = J_{i-1}) = 1 - r_{i-1}$ and $\Pr(J_i = 1 - J_{i-1}) = r_{i-1}$ for $i \ge 2$, with the
loci numbered from $1$. -/
noncomputable def inheritanceDist (r : Fin n → I) (α₀ : I) : PMF (Fin (n + 1) → Fin 2) :=
  PMF.ofFintype (fun j => ENNReal.ofReal ((if j 0 = 0 then (α₀ : ℝ) else 1 - α₀) *
      ∏ k : Fin n, if j k.succ = j k.castSucc then 1 - (r k : ℝ) else r k)) (by
    simp_rw [← wt_apply (fun k => (r k : ℝ)) (α₀ : ℝ)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
        wt_nonneg (fun k => nonneg (r k)) (fun k => le_one (r k)) (nonneg α₀) (le_one α₀) j,
      sum_wt, ENNReal.ofReal_one])

theorem inheritanceDist_apply (r : Fin n → I) (α₀ : I) (j : Fin (n + 1) → Fin 2) :
    inheritanceDist r α₀ j = ENNReal.ofReal ((if j 0 = 0 then (α₀ : ℝ) else 1 - α₀) *
      ∏ k : Fin n, if j k.succ = j k.castSucc then 1 - (r k : ℝ) else r k) := rfl

private theorem toReal_inheritanceDist (r : Fin n → I) (α₀ : I) (j : Fin (n + 1) → Fin 2) :
    (inheritanceDist r α₀ j).toReal = wt (fun k => (r k : ℝ)) α₀ j := by
  rw [inheritanceDist_apply, ← wt_apply]
  exact ENNReal.toReal_ofReal
    (wt_nonneg (fun k => nonneg (r k)) (fun k => le_one (r k)) (nonneg α₀) (le_one α₀) j)

private theorem integral_inheritanceDist (r : Fin n → I) (α₀ : I)
    (f : (Fin (n + 1) → Fin 2) → ℝ) :
    ∫ j, f j ∂(inheritanceDist r α₀).toMeasure = ∑ j, wt (fun k => (r k : ℝ)) α₀ j * f j := by
  rw [PMF.integral_eq_sum]
  simp only [toReal_inheritanceDist, smul_eq_mul]

private theorem measureReal_inheritanceDist (r : Fin n → I) (α₀ : I)
    (p : (Fin (n + 1) → Fin 2) → Prop) [DecidablePred p] :
    (inheritanceDist r α₀).toMeasure.real {j | p j} =
      ∑ j, wt (fun k => (r k : ℝ)) α₀ j * if p j then 1 else 0 := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun j _ => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j
    · simp [toReal_inheritanceDist, hj]
    · simp [hj]
  · by_cases hj : p j
    · simp [Set.indicator_of_mem (show j ∈ {j | p j} from hj), PMF.apply_ne_top]
    · simp [Set.indicator_of_notMem (show j ∉ {j | p j} from hj)]

/-! ### Marginals of the weights -/

/-- The last step of the chain, given the shorter chain. -/
private theorem sum_wt_mul_snoc (r : Fin (n + 1) → ℝ) (α₀ : ℝ)
    (H : (Fin (n + 1) → Fin 2) → Fin 2 → ℝ) :
    ∑ j : Fin (n + 2) → Fin 2, wt r α₀ j * H (Fin.init j) (j (Fin.last (n + 1))) =
      ∑ j, wt (fun k => r k.castSucc) α₀ j * ∑ b : Fin 2,
        (if b = j (Fin.last n) then 1 - r (Fin.last n) else r (Fin.last n)) * H j b := by
  rw [Cslib.MachineLearning.Sequence.HiddenMarkov.sum_snoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [wt_snoc, Fin.init_snoc, Fin.snoc_last, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Summing out the last locus leaves the weights of the shorter chain. -/
private theorem sum_wt_mul_init (r : Fin (n + 1) → ℝ) (α₀ : ℝ)
    (F : (Fin (n + 1) → Fin 2) → ℝ) :
    ∑ j : Fin (n + 2) → Fin 2, wt r α₀ j * F (Fin.init j) =
      ∑ j, wt (fun k => r k.castSucc) α₀ j * F j := by
  refine (sum_wt_mul_snoc r α₀ fun j _ => F j).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.sum_mul, sum_switch, one_mul]

/-! ### The recursion `φ` -/

/-- **Recursion for the marginal transmission.** For a real vector $r = (r_0, \dots, r_{n-1})$,
$\varphi(r) = (\varphi_0(r), \dots, \varphi_n(r)) \in \mathbb R^{n+1}$ is defined by
$\varphi_0(r) = 0$ and $\varphi_{k+1}(r) = r_k + (1 - 2 r_k)\,\varphi_k(r)$ for $k < n$.

Source: [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross
value for mate selection problems* ((5), (6))][ahadi2024development], which numbers the loci from
$1$ and states the recursion as $\varphi_1(r) = 0$, $\varphi_2(r) = r_1$ and
$\varphi_i(r) = r_{i-1} + (1 - 2 r_{i-1})\varphi_{i-1}(r)$ for $i \ge 3$. -/
noncomputable def phi (r : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.induction 0 fun k φk => r k + (1 - 2 * r k) * φk

@[simp]
theorem phi_zero (r : Fin n → ℝ) : phi r 0 = 0 := rfl

theorem phi_succ (r : Fin n → ℝ) (k : Fin n) :
    phi r k.succ = r k + (1 - 2 * r k) * phi r k.castSucc :=
  Fin.induction_succ _ _ k

-- The source's second base case, `φ_2(r) = r_1` in its numbering.
theorem phi_one (r : Fin (n + 1) → ℝ) : phi r 1 = r 0 := by
  simpa using phi_succ r 0

-- `φ` at the first `n + 1` loci only uses the first `n` recombination frequencies.
theorem phi_castSucc (r : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    phi r i.castSucc = phi (fun k => r k.castSucc) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih => rw [← Fin.succ_castSucc, phi_succ, ih, phi_succ]

/-! ### Marginal transmission probabilities -/

/-- With terminal weight `1`, the backward vector of the chain is `1`. -/
private theorem backwardVec_one (r : Fin n → ℝ) :
    ∀ (m t : ℕ) (s : Fin 2), backwardVec (stepW r) (fun _ => (1 : ℝ)) m t s = 1
  | 0, _, _ => rfl
  | m + 1, t, s => by
    simp only [backwardVec, backwardVec_one r m (t + 1), mul_one, sum_stepW]

/-- The forward vector of the chain at `0` follows the recursion `φ`. -/
private theorem forwardVec_zero (r : Fin n → ℝ) (α₀ : ℝ) :
    ∀ (t : ℕ) (ht : t < n + 1),
      forwardVec (initW α₀) (stepW r) t 0 = α₀ + (1 - 2 * α₀) * phi r ⟨t, ht⟩
  | 0, _ => by simp [forwardVec, initW, phi_zero]
  | t + 1, ht => by
    have htn : t < n := by omega
    have hsum := sum_forwardVec r α₀ t
    rw [Fin.sum_univ_two] at hsum
    have hφ := phi_succ r ⟨t, htn⟩
    rw [show (⟨t, htn⟩ : Fin n).succ = ⟨t + 1, ht⟩ from rfl,
      show (⟨t, htn⟩ : Fin n).castSucc = ⟨t, by omega⟩ from rfl] at hφ
    simp only [forwardVec, Fin.sum_univ_two, stepW, extendR, htn, ↓reduceDIte]
    rw [forwardVec_zero r α₀ t (by omega), hφ]
    have h1 : forwardVec (initW α₀) (stepW r) t 1 =
        1 - (α₀ + (1 - 2 * α₀) * phi r ⟨t, by omega⟩) := by
      rw [← forwardVec_zero r α₀ t (by omega)]
      linarith
    rw [h1]
    simp
    ring

/-- The weight of the event `J_i = 0`. -/
private theorem sum_wt_eq_zero (r : Fin n → ℝ) (α₀ : ℝ) (i : Fin (n + 1)) :
    ∑ j, wt r α₀ j * (if j i = 0 then 1 else 0) = α₀ + (1 - 2 * α₀) * phi r i := by
  have h := sum_ite_pathWeight_mul (initW α₀) (stepW r) (fun _ => (1 : ℝ))
    (Nat.lt_succ_iff.mp i.isLt) 0
  rw [backwardVec_one, mul_one, forwardVec_zero r α₀ i i.isLt, Fin.eta] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [wt]

/-- The weighted mean of a function of one coordinate. -/
private theorem sum_wt_mul_apply (r : Fin n → ℝ) (α₀ : ℝ) (i : Fin (n + 1)) (f : Fin 2 → ℝ) :
    ∑ j, wt r α₀ j * f (j i) = (α₀ + (1 - 2 * α₀) * phi r i) * f 0 +
      (1 - α₀ + (2 * α₀ - 1) * phi r i) * f 1 := by
  have hf : ∀ j : Fin (n + 1) → Fin 2, wt r α₀ j * f (j i) =
      wt r α₀ j * (if j i = 0 then 1 else 0) * (f 0 - f 1) + wt r α₀ j * f 1 := by
    intro j
    generalize j i = a
    fin_cases a <;> simp [mul_sub]
  simp_rw [hf, Finset.sum_add_distrib, ← Finset.sum_mul, sum_wt_eq_zero, sum_wt]
  ring

/-- The weight of the event `J_{k+1} = J_k`. -/
private theorem sum_wt_eq_switch : ∀ {n : ℕ} (r : Fin n → ℝ) (α₀ : ℝ) (k : Fin n),
    ∑ j, wt r α₀ j * (if j k.succ = j k.castSucc then 1 else 0) = 1 - r k
  | 0, _, _, k => k.elim0
  | n + 1, r, α₀, k => by
    induction k using Fin.lastCases with
    | last =>
      have h := sum_wt_mul_snoc r α₀ fun j b => if b = j (Fin.last n) then 1 else 0
      rw [show ∑ j : Fin (n + 2) → Fin 2, wt r α₀ j *
          (if j (Fin.last n).succ = j (Fin.last n).castSucc then 1 else 0) = _ from h]
      have hstep : ∀ a : Fin 2, ∑ b : Fin 2, (if b = a then 1 - r (Fin.last n) else
          r (Fin.last n)) * (if b = a then 1 else 0) = 1 - r (Fin.last n) := by
        intro a; fin_cases a <;> simp
      simp_rw [hstep, ← Finset.sum_mul, sum_wt, one_mul]
    | cast k =>
      exact (sum_wt_mul_init r α₀ fun j => if j k.succ = j k.castSucc then 1 else 0).trans
        (sum_wt_eq_switch _ _ k)

/-- The weight of the event `J_i ≠ J_0`, an odd number of switches before locus `i`. -/
private theorem sum_wt_ne_zero_coord : ∀ {n : ℕ} (r : Fin n → ℝ) (α₀ : ℝ) (i : Fin (n + 1)),
    ∑ j, wt r α₀ j * (if j i = j 0 then 0 else 1) = phi r i
  | 0, r, α₀, i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp
  | n + 1, r, α₀, i => by
    induction i using Fin.lastCases with
    | last =>
      have h := sum_wt_mul_snoc r α₀ fun j b => if b = j 0 then 0 else 1
      rw [show ∑ j : Fin (n + 2) → Fin 2,
          wt r α₀ j * (if j (Fin.last (n + 1)) = j 0 then 0 else 1) = _ from h]
      have hstep : ∀ a c : Fin 2, ∑ b : Fin 2, (if b = a then 1 - r (Fin.last n) else
          r (Fin.last n)) * (if b = c then 0 else 1) =
          r (Fin.last n) + (1 - 2 * r (Fin.last n)) * (if a = c then 0 else 1) := by
        intro a c
        fin_cases a <;> fin_cases c <;> simp <;> ring
      simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_wt, one_mul]
      have hsum : ∑ x : Fin (n + 1) → Fin 2, wt (fun k => r k.castSucc) α₀ x *
          ((1 - 2 * r (Fin.last n)) * (if x (Fin.last n) = x 0 then 0 else 1)) =
          (1 - 2 * r (Fin.last n)) * ∑ x, wt (fun k => r k.castSucc) α₀ x *
            (if x (Fin.last n) = x 0 then 0 else 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hsum, sum_wt_ne_zero_coord, ← Fin.succ_last, phi_succ, phi_castSucc]
    | cast i =>
      rw [phi_castSucc, ← sum_wt_ne_zero_coord]
      exact sum_wt_mul_init r α₀ fun j => if j i = j 0 then 0 else 1

/-- **The inheritance distribution meets its defining conditions.** Let $J$ be a random vector
with values in $\{0, 1\}^{n+1}$, indexed by the loci $0, \dots, n$, whose law under a measure $P$
is the inheritance distribution $\mathcal I(r, \alpha_0)$ for $r \in [0, 1]^n$ and
$\alpha_0 \in [0, 1]$: the law of the two-state Markov chain on $\{0, 1\}$, along the loci, that
starts at $0$ with probability $\alpha_0$ and switches value from locus $k$ to locus $k + 1$ with
probability $r_k$. Then $P(J_0 = 0) = \alpha_0$ and $P(J_0 = 1) = 1 - \alpha_0$, and for every
$k < n$, $P(J_{k+1} = J_k) = 1 - r_k$ and $P(J_{k+1} = 1 - J_k) = r_k$.

Source: [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross
value for mate selection problems* (Definition 2, (3), (4))][ahadi2024development], which takes
these conditions as the definition, for $r \in [0, 0.5]^{N-1}$ and loci numbered from $1$. -/
theorem inheritanceDist_spec {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : Fin n → I} {α₀ : I} {J : Ω → Fin (n + 1) → Fin 2}
    (hJ : HasLaw J (inheritanceDist r α₀).toMeasure P) :
    P.real {ω | J ω 0 = 0} = α₀ ∧ P.real {ω | J ω 0 = 1} = 1 - α₀ ∧
      ∀ k : Fin n, P.real {ω | J ω k.succ = J ω k.castSucc} = 1 - r k ∧
        P.real {ω | J ω k.succ = 1 - J ω k.castSucc} = r k := by
  have hmeas : ∀ p : (Fin (n + 1) → Fin 2) → Prop, MeasurableSet {j | p j} :=
    fun p => (Set.toFinite _).measurableSet
  classical
  refine ⟨?_, ?_, fun k => ⟨?_, ?_⟩⟩
  · rw [hJ.measureReal_eq (hmeas fun j => j 0 = 0), measureReal_inheritanceDist,
      sum_wt_eq_zero, phi_zero, mul_zero, add_zero]
  · rw [hJ.measureReal_eq (hmeas fun j => j 0 = 1), measureReal_inheritanceDist]
    have := sum_wt_mul_apply (fun k => (r k : ℝ)) α₀ 0 fun a => if a = 1 then 1 else 0
    simp only [phi_zero] at this
    simpa using this
  · rw [hJ.measureReal_eq (hmeas fun j => j k.succ = j k.castSucc), measureReal_inheritanceDist,
      sum_wt_eq_switch]
  · rw [hJ.measureReal_eq (hmeas fun j => j k.succ = 1 - j k.castSucc),
      measureReal_inheritanceDist]
    have hne : ∀ j : Fin (n + 1) → Fin 2, (if j k.succ = 1 - j k.castSucc then (1 : ℝ) else 0) =
        1 - if j k.succ = j k.castSucc then 1 else 0 := by
      intro j
      generalize j k.succ = a
      generalize j k.castSucc = b
      fin_cases a <;> fin_cases b <;> simp
    simp_rw [hne, mul_sub, mul_one, Finset.sum_sub_distrib, sum_wt, sum_wt_eq_switch]
    ring

/-- **Marginal transmission probabilities (Proposition 1).** Let $J$ be a random vector with values
in $\{0, 1\}^{n+1}$, indexed by the loci $0, \dots, n$, whose law under a measure $P$ is the
inheritance distribution $\mathcal I(r, \alpha_0)$ for $r \in [0, 1]^n$ and $\alpha_0 \in [0, 1]$,
the law of the two-state Markov chain on $\{0, 1\}$, along the loci, that starts at $0$ with
probability $\alpha_0$ and switches value from locus $k$ to locus $k + 1$ with probability $r_k$,
and let $\varphi_0(r) = 0$ and $\varphi_{k+1}(r) = r_k + (1 - 2 r_k)\varphi_k(r)$ for $k < n$.
Then for every locus $i$, $P(J_i = 0) = \alpha_0 + (1 - 2\alpha_0)\varphi_i(r)$ and
$P(J_i = 1) = 1 - \alpha_0 + (2\alpha_0 - 1)\varphi_i(r)$.

Source: [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross
value for mate selection problems* (Proposition 1, (7a), (7b))][ahadi2024development], which is
stated there for $J \sim \mathcal I(r, \alpha_0)$ as its Definition 2 defines it, for
$r \in [0, 0.5]^{N-1}$ and loci numbered from $1$. -/
theorem inheritanceDist_marginal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : Fin n → I} {α₀ : I} {J : Ω → Fin (n + 1) → Fin 2}
    (hJ : HasLaw J (inheritanceDist r α₀).toMeasure P) (i : Fin (n + 1)) :
    P.real {ω | J ω i = 0} = α₀ + (1 - 2 * α₀) * phi (fun k => (r k : ℝ)) i ∧
      P.real {ω | J ω i = 1} = 1 - α₀ + (2 * α₀ - 1) * phi (fun k => (r k : ℝ)) i := by
  have hmeas : ∀ p : (Fin (n + 1) → Fin 2) → Prop, MeasurableSet {j | p j} :=
    fun p => (Set.toFinite _).measurableSet
  classical
  refine ⟨?_, ?_⟩
  · rw [hJ.measureReal_eq (hmeas fun j => j i = 0), measureReal_inheritanceDist, sum_wt_eq_zero]
  · rw [hJ.measureReal_eq (hmeas fun j => j i = 1), measureReal_inheritanceDist]
    simpa using sum_wt_mul_apply (fun k => (r k : ℝ)) α₀ i fun a => if a = 1 then 1 else 0

-- `φ_i(r)` is the probability that `J_i` differs from `J_0`, that is, of an odd number of
-- switches between locus `0` and locus `i`.
theorem inheritanceDist_ne_zero_coord {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : Fin n → I} {α₀ : I} {J : Ω → Fin (n + 1) → Fin 2}
    (hJ : HasLaw J (inheritanceDist r α₀).toMeasure P) (i : Fin (n + 1)) :
    P.real {ω | J ω i ≠ J ω 0} = phi (fun k => (r k : ℝ)) i := by
  classical
  rw [hJ.measureReal_eq (p := fun j => j i ≠ j 0) (Set.toFinite _).measurableSet,
    measureReal_inheritanceDist]
  simp_rw [ne_eq, ite_not]
  exact sum_wt_ne_zero_coord _ _ i

/-- **Unbiased segregation (Corollary 1).** Let $J$ be a random vector with values in
$\{0, 1\}^{n+1}$, indexed by the loci $0, \dots, n$, whose law under a measure $P$ is the
inheritance distribution $\mathcal I(r, 1/2)$ for any $r \in [0, 1]^n$: the law of the two-state
Markov chain on $\{0, 1\}$, along the loci, that starts at $0$ with probability $1/2$ and switches
value from locus $k$ to locus $k + 1$ with probability $r_k$. Then for every locus $i$,
$P(J_i = 0) = P(J_i = 1) = 1/2$, and the mean of $J_i$, read as a real number, is
$\mathbb E[J_i] = 1/2$.

Source: [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross
value for mate selection problems* (Corollary 1, (8), (9))][ahadi2024development], which is
stated there assuming Mendel's second law and $\alpha_0 = 0.5$, for $J \sim \mathcal I(r, \alpha_0)$
as its Definition 2 defines it and $r \in [0, 0.5]^{N-1}$. -/
theorem inheritanceDist_marginal_half {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : Fin n → I} {α₀ : I} (hα₀ : (α₀ : ℝ) = 1 / 2) {J : Ω → Fin (n + 1) → Fin 2}
    (hJ : HasLaw J (inheritanceDist r α₀).toMeasure P) (i : Fin (n + 1)) :
    P.real {ω | J ω i = 0} = 1 / 2 ∧ P.real {ω | J ω i = 1} = 1 / 2 ∧
      ∫ ω, (J ω i : ℝ) ∂P = 1 / 2 := by
  obtain ⟨h₀, h₁⟩ := inheritanceDist_marginal hJ i
  refine ⟨by rw [h₀, hα₀]; ring, by rw [h₁, hα₀]; ring, ?_⟩
  have h := hJ.integral_comp (f := fun j => (j i : ℝ))
    (measurable_of_countable _).aestronglyMeasurable
  simp only [Function.comp_def] at h
  rw [h, integral_inheritanceDist, sum_wt_mul_apply _ _ i fun a => (a : ℝ), hα₀]
  simp
  ring

/-! ### The expected and predicted cross values -/

/-- **Expected cross value.** For genotype matrices $L^1, L^2$ over $n + 1$ loci, recombination
frequencies $r \in [0, 1]^n$ and $\alpha_0 \in [0, 1]$, let $(J^1, J^2, J^3)$ have the product law
of three copies of the inheritance distribution $\mathcal I(r, \alpha_0)$ on
$(\{0, 1\}^{n+1})^3$, the joint law of three independent random vectors with law
$\mathcal I(r, \alpha_0)$, which is the law of the two-state Markov chain on $\{0, 1\}$, along the
loci, that starts at $0$ with probability $\alpha_0$ and switches value from locus $k$ to locus
$k + 1$ with probability $r_k$. Write $\mathrm{gam}(L, J)$ for the gamete of a genotype matrix $L$
under an inheritance vector $J$, whose entry at locus $i$ is $L_{i, J_i}$. Let
$g^1 = \mathrm{gam}(L^1, J^1)$ and $g^2 = \mathrm{gam}(L^2, J^2)$ be the parents' gametes,
$[g^1, g^2]$ the genotype matrix of their child, with columns $g^1$ and $g^2$, and
$g^3 = \mathrm{gam}([g^1, g^2], J^3)$ the child's gamete. The expected cross value
$\mathrm{ECV}(L^1, L^2, r, \alpha_0)$ is the expected number $\mathbb E \sum_{i=0}^{n} g^3_i$ of
desirable alleles in $g^3$.

Source: introduced here, for the expected cross value of [Ahadi, Balasundaram, Borrero and Chen,
*Development and optimization of expected cross value for mate selection problems* (Definitions 4
and 6, (12), (14))][ahadi2024development], which is stated there for $r \in [0, 0.5]^{N-1}$. -/
noncomputable def expectedCrossValue (L₁ L₂ : GenotypeMatrix (n + 1)) (r : Fin n → I) (α₀ : I) :
    ℝ :=
  ∫ J, ∑ i, (crossGamete L₁ L₂ (J 0) (J 1) (J 2) i : ℝ)
    ∂Measure.pi fun _ : Fin 3 => (inheritanceDist r α₀).toMeasure

/-- **Predicted cross value.** For genotype matrices $L^1, L^2$ over $n + 1$ loci, recombination
frequencies $r \in [0, 1]^n$ and $\alpha_0 \in [0, 1]$, let $(J^1, J^2, J^3)$ have the product law
of three copies of the inheritance distribution $\mathcal I(r, \alpha_0)$ on
$(\{0, 1\}^{n+1})^3$, the joint law of three independent random vectors with law
$\mathcal I(r, \alpha_0)$, which is the law of the two-state Markov chain on $\{0, 1\}$, along the
loci, that starts at $0$ with probability $\alpha_0$ and switches value from locus $k$ to locus
$k + 1$ with probability $r_k$. Write $\mathrm{gam}(L, J)$ for the gamete of a genotype matrix $L$
under an inheritance vector $J$, whose entry at locus $i$ is $L_{i, J_i}$, and let
$g^3 = \mathrm{gam}([g^1, g^2], J^3)$ be the gamete of the child of the cross, where
$g^1 = \mathrm{gam}(L^1, J^1)$, $g^2 = \mathrm{gam}(L^2, J^2)$, and $[g^1, g^2]$ is the genotype
matrix with columns $g^1$ and $g^2$. The predicted cross value $\mathrm{PCV}(L^1, L^2, r, \alpha_0)$
is the probability that every allele of $g^3$ is desirable: $g^3_i = 1$ for every locus $i$.

Source: introduced here, for the predicted cross value of Y. Han, J. N. Cameron, L. Wang and
W. D. Beavis, *The predicted cross value for genetic introgression of multiple alleles*, Genetics
205 (2017) 1409–1423 (Definition 0.6) (not read; unverified), for $\alpha_0 = 1/2$, and of
[Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross value for
mate selection problems* (Definition 5, (13))][ahadi2024development], which is stated there for
$r \in [0, 0.5]^{N-1}$. -/
noncomputable def predictedCrossValue (L₁ L₂ : GenotypeMatrix (n + 1)) (r : Fin n → I)
    (α₀ : I) : ℝ :=
  (Measure.pi fun _ : Fin 3 => (inheritanceDist r α₀).toMeasure).real
    {J | ∀ i, crossGamete L₁ L₂ (J 0) (J 1) (J 2) i = 1}

/-- **Cross values of independent inheritance vectors.** Let $J^1, J^2, J^3$ be independent random
vectors with values in $\{0, 1\}^{n+1}$, indexed by the loci $0, \dots, n$, each with law
$\mathcal I(r, \alpha_0)$ under a measure $P$, for $r \in [0, 1]^n$ and $\alpha_0 \in [0, 1]$: the
inheritance distribution, the law of the two-state Markov chain on $\{0, 1\}$, along the loci,
that starts at $0$ with probability $\alpha_0$ and switches value from locus $k$ to locus $k + 1$
with probability $r_k$. For genotype matrices $L^1, L^2$ over these loci, write
$\mathrm{gam}(L, J)$ for the gamete of a genotype matrix $L$ under an inheritance vector $J$, whose
entry at locus $i$ is $L_{i, J_i}$, and let $g^1 = \mathrm{gam}(L^1, J^1)$,
$g^2 = \mathrm{gam}(L^2, J^2)$ and $g^3 = \mathrm{gam}([g^1, g^2], J^3)$, where $[g^1, g^2]$ is the
genotype matrix with columns $g^1$ and $g^2$. Then the mean of $\sum_{i=0}^{n} g^3_i$ under $P$ is
the expected cross value $\mathrm{ECV}(L^1, L^2, r, \alpha_0)$, the same mean when
$(J^1, J^2, J^3)$ has the product law of three copies of $\mathcal I(r, \alpha_0)$, and the
probability under $P$ that $g^3_i = 1$ for every locus $i$ is the predicted cross value
$\mathrm{PCV}(L^1, L^2, r, \alpha_0)$, the same probability under that product law.

Source: [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross
value for mate selection problems* (Definitions 4 to 6, (12) to (14))][ahadi2024development],
which defines both values this way for $r \in [0, 0.5]^{N-1}$. -/
theorem crossValues_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (L₁ L₂ : GenotypeMatrix (n + 1)) {r : Fin n → I} {α₀ : I}
    {J₁ J₂ J₃ : Ω → Fin (n + 1) → Fin 2}
    (h₁ : HasLaw J₁ (inheritanceDist r α₀).toMeasure P)
    (h₂ : HasLaw J₂ (inheritanceDist r α₀).toMeasure P)
    (h₃ : HasLaw J₃ (inheritanceDist r α₀).toMeasure P) (hind : iIndepFun ![J₁, J₂, J₃] P) :
    ∫ ω, ∑ i, (crossGamete L₁ L₂ (J₁ ω) (J₂ ω) (J₃ ω) i : ℝ) ∂P =
        expectedCrossValue L₁ L₂ r α₀ ∧
      P.real {ω | ∀ i, crossGamete L₁ L₂ (J₁ ω) (J₂ ω) (J₃ ω) i = 1} =
        predictedCrossValue L₁ L₂ r α₀ := by
  have hlaw : HasLaw (fun ω k => ![J₁, J₂, J₃] k ω)
      (Measure.pi fun _ : Fin 3 => (inheritanceDist r α₀).toMeasure) P :=
    hind.hasLaw_pi fun k => by fin_cases k <;> assumption
  refine ⟨?_, ?_⟩
  · have h := hlaw.integral_comp
      (f := fun J : Fin 3 → Fin (n + 1) → Fin 2 =>
        ∑ i, (crossGamete L₁ L₂ (J 0) (J 1) (J 2) i : ℝ))
      (measurable_of_countable _).aestronglyMeasurable
    simpa [Function.comp_def, expectedCrossValue] using h
  · have h := hlaw.measureReal_eq
      (p := fun J : Fin 3 → Fin (n + 1) → Fin 2 =>
        ∀ i, crossGamete L₁ L₂ (J 0) (J 1) (J 2) i = 1) (Set.toFinite _).measurableSet
    simpa [predictedCrossValue] using h

/-- The mean of a product of functions of the three coordinates of the product law. -/
private theorem integral_pi_three {X : Type*} {mX : MeasurableSpace X} (μ : Measure X)
    [IsProbabilityMeasure μ] (a b c : X → ℝ) :
    ∫ J, a (J 0) * b (J 1) * c (J 2) ∂(Measure.pi fun _ : Fin 3 => μ) =
      (∫ x, a x ∂μ) * (∫ x, b x ∂μ) * (∫ x, c x ∂μ) := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun k : Fin 3 => ![a, b, c] k)
    (μ := fun _ => μ)
  simpa [Fin.prod_univ_three] using h

/-- The mean of a function of one coordinate under the inheritance distribution. -/
private theorem integral_inheritanceDist_apply (r : Fin n → I) (α₀ : I) (i : Fin (n + 1))
    (f : Fin 2 → ℝ) :
    ∫ j, f (j i) ∂(inheritanceDist r α₀).toMeasure =
      (α₀ + (1 - 2 * α₀) * phi (fun k => (r k : ℝ)) i) * f 0 +
        (1 - α₀ + (2 * α₀ - 1) * phi (fun k => (r k : ℝ)) i) * f 1 := by
  rw [integral_inheritanceDist, sum_wt_mul_apply]

-- The mean of one allele of the child's gamete: with `q = 1 - α₀ + (2 α₀ - 1) φ_i(r)`, it is
-- `(1 - q)² L¹_{i,0} + q (1 - q) (L¹_{i,1} + L²_{i,0}) + q² L²_{i,1}`.
theorem integral_crossGamete_apply (L₁ L₂ : GenotypeMatrix (n + 1)) (r : Fin n → I) (α₀ : I)
    (i : Fin (n + 1)) :
    ∫ J, (crossGamete L₁ L₂ (J 0) (J 1) (J 2) i : ℝ)
        ∂Measure.pi (fun _ : Fin 3 => (inheritanceDist r α₀).toMeasure) =
      (1 - (1 - α₀ + (2 * α₀ - 1) * phi (fun k => (r k : ℝ)) i)) ^ 2 * (L₁ i 0 : ℝ) +
        (1 - α₀ + (2 * α₀ - 1) * phi (fun k => (r k : ℝ)) i) *
          (1 - (1 - α₀ + (2 * α₀ - 1) * phi (fun k => (r k : ℝ)) i)) *
            ((L₁ i 1 : ℝ) + L₂ i 0) +
        (1 - α₀ + (2 * α₀ - 1) * phi (fun k => (r k : ℝ)) i) ^ 2 * (L₂ i 1 : ℝ) := by
  set μ := (inheritanceDist r α₀).toMeasure
  have hsplit : ∀ J : Fin 3 → Fin (n + 1) → Fin 2,
      (crossGamete L₁ L₂ (J 0) (J 1) (J 2) i : ℝ) =
        (L₁ i (J 0 i) : ℝ) * (fun _ => (1 : ℝ)) (J 1) * (if J 2 i = 0 then 1 else 0) +
          (fun _ => (1 : ℝ)) (J 0) * (L₂ i (J 1 i) : ℝ) * (if J 2 i = 0 then 0 else 1) := by
    intro J
    rw [crossGamete_apply]
    split_ifs <;> simp
  simp_rw [hsplit]
  rw [integral_add (Integrable.of_finite) (Integrable.of_finite)]
  rw [integral_pi_three μ (fun j => (L₁ i (j i) : ℝ)) (fun _ => 1)
      (fun j => if j i = 0 then 1 else 0),
    integral_pi_three μ (fun _ => 1) (fun j => (L₂ i (j i) : ℝ))
      (fun j => if j i = 0 then 0 else 1)]
  rw [integral_inheritanceDist_apply r α₀ i (fun a => (L₁ i a : ℝ)),
    integral_inheritanceDist_apply r α₀ i (fun a => (L₂ i a : ℝ)),
    integral_inheritanceDist_apply r α₀ i (fun a => if a = 0 then 1 else 0),
    integral_inheritanceDist_apply r α₀ i (fun a => if a = 0 then 0 else 1)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  simp
  ring

/-- **Closed form of the expected cross value (Remark 1).** For genotype matrices $L^1, L^2$ over
loci $0, \dots, n$, with entries read as the real numbers $0$ and $1$, recombination frequencies
$r \in [0, 1]^n$ and $\alpha_0 \in [0, 1]$, let $\varphi_0(r) = 0$,
$\varphi_{k+1}(r) = r_k + (1 - 2 r_k)\varphi_k(r)$ for $k < n$, and
$q_i = 1 - \alpha_0 + (2\alpha_0 - 1)\varphi_i(r)$. Write $\mathrm{gam}(L, J)$ for the gamete of a
genotype matrix $L$ under an inheritance vector $J$, whose entry at locus $i$ is $L_{i, J_i}$, and
$[g^1, g^2]$ for the genotype matrix with columns $g^1$ and $g^2$. The expected cross value, the
expected number of desirable alleles in the gamete
$g^3 = \mathrm{gam}([\mathrm{gam}(L^1, J^1), \mathrm{gam}(L^2, J^2)], J^3)$ for independent
$J^1, J^2, J^3$ with law $\mathcal I(r, \alpha_0)$, the law of the two-state Markov chain on
$\{0, 1\}$, along the loci, that starts at $0$ with probability $\alpha_0$ and switches value from
locus $k$ to locus $k + 1$ with probability $r_k$, is

$$\mathrm{ECV}(L^1, L^2, r, \alpha_0) = \sum_{i=0}^{n} \Big[L^1_{i,0} +
q_i\big(L^1_{i,1} - 2L^1_{i,0} + L^2_{i,0}\big) +
q_i^2\big(L^2_{i,1} + L^1_{i,0} - L^1_{i,1} - L^2_{i,0}\big)\Big].$$

Source: [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross
value for mate selection problems* (Remark 1)][ahadi2024development], which is stated there for
inheritance vectors with law $\mathcal I(r, \alpha_0)$ as its Definition 2 defines it, for
$r \in [0, 0.5]^{N-1}$, with the loci and the columns numbered from $1$. -/
theorem expectedCrossValue_eq (L₁ L₂ : GenotypeMatrix (n + 1)) (r : Fin n → I) (α₀ : I) :
    expectedCrossValue L₁ L₂ r α₀ = ∑ i, ((L₁ i 0 : ℝ) +
      (1 - α₀ + (2 * α₀ - 1) * phi (fun k => (r k : ℝ)) i) *
        ((L₁ i 1 : ℝ) - 2 * L₁ i 0 + L₂ i 0) +
      (1 - α₀ + (2 * α₀ - 1) * phi (fun k => (r k : ℝ)) i) ^ 2 *
        ((L₂ i 1 : ℝ) + L₁ i 0 - L₁ i 1 - L₂ i 0)) := by
  rw [expectedCrossValue, integral_finsetSum _ fun i _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_crossGamete_apply]
  ring

/-- **Expected cross value under unbiased segregation (Theorem 1).** For genotype matrices
$L^1, L^2$ over loci $0, \dots, n$, with entries read as the real numbers $0$ and $1$, and any
recombination frequencies $r \in [0, 1]^n$, write $\mathrm{gam}(L, J)$ for the gamete of a genotype
matrix $L$ under an inheritance vector $J$, whose entry at locus $i$ is $L_{i, J_i}$, and
$[g^1, g^2]$ for the genotype matrix with columns $g^1$ and $g^2$. The expected cross value at
$\alpha_0 = 1/2$, the expected number of desirable alleles in the gamete
$g^3 = \mathrm{gam}([\mathrm{gam}(L^1, J^1), \mathrm{gam}(L^2, J^2)], J^3)$ for independent
$J^1, J^2, J^3$ with law $\mathcal I(r, 1/2)$, the law of the two-state Markov chain on
$\{0, 1\}$, along the loci, that starts at $0$ with probability $1/2$ and switches value from
locus $k$ to locus $k + 1$ with probability $r_k$, is

$$\mathrm{ECV}(L^1, L^2, r, 1/2) = \frac14 \sum_{i=0}^{n} \big(L^1_{i,0} + L^1_{i,1} +
L^2_{i,0} + L^2_{i,1}\big).$$

Source: [Ahadi, Balasundaram, Borrero and Chen, *Development and optimization of expected cross
value for mate selection problems* (Theorem 1, (15))][ahadi2024development], which is stated
there assuming Mendel's second law and $\alpha_0 = 0.5$, for inheritance vectors with law
$\mathcal I(r, \alpha_0)$ as its Definition 2 defines it and $r \in [0, 0.5]^{N-1}$. -/
theorem expectedCrossValue_half (L₁ L₂ : GenotypeMatrix (n + 1)) (r : Fin n → I) {α₀ : I}
    (hα₀ : (α₀ : ℝ) = 1 / 2) :
    expectedCrossValue L₁ L₂ r α₀ =
      1 / 4 * ∑ i, ((L₁ i 0 : ℝ) + L₁ i 1 + L₂ i 0 + L₂ i 1) := by
  rw [expectedCrossValue_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hα₀]
  ring

end Domains.Biology.StatisticalGenetics.ExpectedCrossValue
