/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact biased sampling by the first unequal digit

Use the supplied binary expansion as an oracle. At the first mismatch compare the random bit
with the expansion bit; a smaller random bit means heads. An arbitrary expansion may be used,
including one ending in repeated ones. Cost is charged for each round actually reached, not
for a predetermined precision. We analyze digit access and comparison charges, rather than
formalizing the transition table of a probabilistic Turing machine.

This module does not reuse the DDG-tree model `Cslib.Algorithms.Lean.Sampling.DDGTree` of
`CSLibExt`, because `MathlibExt` may not import CSLib; it works directly with Mathlib's product
measure on digit streams `ℕ → Fin 2`.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
January 2007 web draft, Lemma 7.14, p. 124 (p. 7.10),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

namespace ProbabilityTheory.FirstUnequalDigit

open MeasureTheory Set Filter
open scoped ENNReal

/-- **Independent fair binary digits.**
The random tape is an infinite sequence of zeros and ones, indexed starting at zero. Its law is
the product of the uniform probability measures on the two-element digit alphabet.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §7.4.3, Lemma 7.14 and its proof, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source compares fair bits with successive binary digits of the bias; it gives expected
time $O(1)$ when obtaining digit $i$ costs polynomial time in $i$. The infinite product
probability measure with zero-based indices is the representation used here. -/
public noncomputable abbrev tapeLaw : Measure (ℕ → Fin 2) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set (Fin 2))

/-- **Finite observation of the digit comparator.**
For a fixed expansion $d$ and a tape $u$ of binary digits indexed from zero, inspect at most
$j$ digits. Return no answer if all inspected digits match. Otherwise return heads (true) if
the tape digit at the first difference is smaller, or tails (false) if it is larger.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §7.4.3, Lemma 7.14 and its proof, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source compares fair bits with successive binary digits of the bias; it gives expected
time $O(1)$ when obtaining digit $i$ costs polynomial time in $i$. The finite scan, its
optional output and the convention for exhausting a prefix are defined here. -/
@[expose] public def scan (d u : ℕ → Fin 2) : ℕ → Option Bool
  | 0 => none
  | j + 1 => (scan d u j).orElse fun _ ↦ if u j = d j then none else some (decide (u j < d j))

private theorem scan_none (d u : ℕ → Fin 2) (j : ℕ) :
    scan d u j = none ↔ ∀ i < j, u i = d i := by
  induction j with
  | zero => simp [scan]
  | succ j ih =>
    rw [Nat.forall_lt_succ_right, ← ih]
    cases h : scan d u j <;> simp [scan, h]

private def prefixSet (d : ℕ → Fin 2) (j : ℕ) : Set (ℕ → Fin 2) :=
  (Finset.range j : Set ℕ).pi fun i ↦ {d i}

private theorem mem_prefix {d u : ℕ → Fin 2} {j : ℕ} : u ∈ prefixSet d j ↔ ∀ i < j, u i = d i := by
  simp [prefixSet, Set.mem_pi]

private theorem measurable_prefix (d : ℕ → Fin 2) (j : ℕ) : MeasurableSet (prefixSet d j) :=
  MeasurableSet.pi (Finset.range j).countable_toSet fun _ _ ↦ measurableSet_singleton _

private theorem prob_prefix (d : ℕ → Fin 2) (j : ℕ) :
    tapeLaw (prefixSet d j) = (2⁻¹ : ℝ≥0∞) ^ j := by
  rw [prefixSet, tapeLaw, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  simp [uniformOn_univ, div_eq_mul_inv]

/-- **Exact continuation probability for a digit-by-digit comparison.**
Fix any binary expansion digits $d_0,d_1,\ldots$. On independent fair tape bits the comparison
has not yet returned an answer after $j$ inspections with probability exactly $2^{-j}$,
including $j=0$. This is the chance of reaching the next round.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §7.4.3, Lemma 7.14 and its proof, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source compares fair bits with successive binary digits of the bias; it gives expected
time $O(1)$ when obtaining digit $i$ costs polynomial time in $i$. The proof gives the
matching-prefix probability $2^{-i}$; here it is a measure identity including the empty
prefix. -/
public theorem prob_no_answer (d : ℕ → Fin 2) (j : ℕ) :
    tapeLaw {u | scan d u j = none} = (2⁻¹ : ℝ≥0∞) ^ j := by
  convert prob_prefix d j using 2
  ext u
  exact (scan_none d u j).trans mem_prefix.symm

/-- **Almost-sure termination of the digit comparator.**
For any supplied stream of binary bias digits, independent fair tape bits almost surely yield
a heads or tails answer after finitely many inspections. No bound on the stopping time is
imposed and no uniqueness convention for binary expansions is needed.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §7.4.3, Lemma 7.14 and its proof, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source compares fair bits with successive binary digits of the bias; it gives expected
time $O(1)$ when obtaining digit $i$ costs polynomial time in $i$. The almost-sure termination
statement for every supplied digit stream is proved here in the product-measure model. -/
public theorem ae_terminates (d : ℕ → Fin 2) : ∀ᵐ u ∂tapeLaw, ∃ j, scan d u j ≠ none := by
  rw [ae_iff]
  apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) (r := 2⁻¹) (by norm_num)
  intro j
  simp only [ENNReal.coe_one, one_mul, ← prob_no_answer d j]
  exact measure_mono fun u hu ↦ not_ne_iff.mp (fun hn ↦ hu ⟨j, hn⟩)

private def headsAt (d : ℕ → Fin 2) (j : ℕ) : Set (ℕ → Fin 2) :=
  {u | scan d u j = none ∧ u j < d j}

private theorem headsAt_eq (d : ℕ → Fin 2) (j : ℕ) :
    headsAt d j = if d j = 1 then prefixSet (Function.update d j 0) (j + 1) else ∅ := by
  ext u
  by_cases h : d j = 1
  · simp only [h, ite_true, headsAt, mem_ofPred_eq, scan_none, mem_prefix, Nat.forall_lt_succ_right,
      Function.update_self]
    simp +contextual [Function.update_of_ne, Nat.ne_of_lt, Fin.lt_one_iff]
  · have hz : d j = 0 := by omega
    simp [headsAt, hz]

private theorem disjoint_headsAt (d : ℕ → Fin 2) :
    Pairwise (Function.onFun Disjoint (headsAt d)) := by
  intro i j hne
  wlog hlt : i < j generalizing i j
  · exact (this hne.symm (by omega)).symm
  apply Set.disjoint_left.mpr
  intro u hi hj
  exact hi.2.ne ((scan_none _ _ _).1 hj.1 i hlt)

private theorem scan_true (d u : ℕ → Fin 2) (j : ℕ) :
    scan d u j = some true ↔ ∃ i < j, u ∈ headsAt d i := by
  induction j with
  | zero => simp [scan]
  | succ j ih =>
    rw [Nat.exists_lt_succ_right, ← ih]
    cases h : scan d u j with
    | none =>
      by_cases he : u j = d j <;> simp [scan, headsAt, h, he]
    | some b => simp [scan, headsAt, h]

/-- **Exact heads mass for any supplied binary expansion.**
Let $d_i\in\{0,1\}$ for $i\ge0$. On an independent fair bit stream, eventually answering heads
has probability $\rho=\sum_{i\ge0} d_i 2^{-(i+1)}$. This includes biases zero and one. For
dyadic biases either expansion gives the same probability.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §7.4.3, Lemma 7.14 and its proof, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source compares fair bits with successive binary digits of the bias; it gives expected
time $O(1)$ when obtaining digit $i$ costs polynomial time in $i$. The exact product-measure
statement covering both endpoints and either expansion at dyadic values is proved here. -/
public theorem prob_heads (d : ℕ → Fin 2) :
    tapeLaw {u | ∃ j, scan d u j = some true} = ENNReal.ofReal (Real.ofDigits d) := by
  have he : {u | ∃ j, scan d u j = some true} = ⋃ i, headsAt d i := by
    ext u
    simp only [Set.mem_iUnion, mem_ofPred_eq, scan_true]
    exact ⟨fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i+1, i, Nat.lt_succ_self _, hi⟩⟩
  have hm (i : ℕ) : MeasurableSet (headsAt d i) := by
    rw [headsAt_eq]
    split
    · exact measurable_prefix _ _
    · exact MeasurableSet.empty
  rw [he, measure_iUnion (disjoint_headsAt d) hm,
    Real.ofDigits, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.ofDigitsTerm_nonneg)
      Real.summable_ofDigitsTerm]
  apply tsum_congr
  intro i
  rw [headsAt_eq]
  by_cases hi : d i = 1
  · simp [hi, prob_prefix, Real.ofDigitsTerm, ENNReal.ofReal_inv_of_pos, ENNReal.inv_pow]
  · have hz : d i = 0 := by omega
    simp [Real.ofDigitsTerm, hz]

/-- **Every bias in the closed unit interval admits an exact comparison sampler.**
For each real $0\le\rho\le1$, there exists a binary digit stream representing $\rho$ such that
comparison with independent fair bits stops almost surely and returns heads with probability
$\rho$. Existence of a digit stream does not assert that its digits are computable.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §7.4.3, Lemma 7.14 and its proof, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source compares fair bits with successive binary digits of the bias; it gives expected
time $O(1)$ when obtaining digit $i$ costs polynomial time in $i$. Existence on the closed
interval in this measure model, without any computational assumption on the chosen digits, is
proved here. -/
public theorem exists_sampler {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) :
    ∃ d : ℕ → Fin 2, Real.ofDigits d = ρ ∧ (∀ᵐ u ∂tapeLaw, ∃ j, scan d u j ≠ none) ∧
      tapeLaw {u | ∃ j, scan d u j = some true} = ENNReal.ofReal ρ := by
  obtain ⟨d, _, hd⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) hρ
  exact ⟨d, hd, ae_terminates d, (prob_heads d).trans (congrArg ENNReal.ofReal hd)⟩

/-- **Expected comparison cost is the sum of the reach-weighted charges.**
At round $j+1$, charge a nonnegative integer $c_j$ for obtaining the supplied binary digit $d_j$,
reading a fair bit and comparing them. The round is charged precisely when the first $j$ digits
matched. Under independent fair bits the expected total charge equals $\sum_{j\ge0} c_j2^{-j}$,
as a nonnegative extended real, whether or not the series is finite.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §7.4.3, Lemma 7.14 and its proof, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source compares fair bits with successive binary digits of the bias; it gives expected
time $O(1)$ when obtaining digit $i$ costs polynomial time in $i$. The formula for arbitrary
nonnegative integer stage charges with possibly infinite expectation is proved here; the
source uses polynomial-time digit access. -/
public theorem expected_charge (d : ℕ → Fin 2) (c : ℕ → ℕ) :
    (∫⁻ u, ∑' j, {v | scan d v j = none}.indicator (fun _ ↦ (c j : ℝ≥0∞)) u ∂tapeLaw) =
      ∑' j, (c j : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ j := by
  have hm (j : ℕ) : MeasurableSet {v | scan d v j = none} := by
    convert measurable_prefix d j using 1
    ext u
    exact (scan_none d u j).trans mem_prefix.symm
  rw [lintegral_tsum (fun j ↦ (measurable_const.indicator (hm j)).aemeasurable)]
  simp_rw [lintegral_indicator_const (hm _), prob_no_answer]

/-- **Polynomial-time access to the bias digits gives finite expected work.**
Fix binary expansion digits $d_j$ indexed from zero, and sample by comparing an independent fair
tape with them in order until the first disagreement. Suppose the cost of digit access, toss and
comparison in round $j+1$ is at most $A(j + 1)^k$, for fixed natural numbers $A,k$. With integer
round charges $c_j$ satisfying this bound, the expectation of the accumulated cost is finite.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §7.4.3, Lemma 7.14 and its proof, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source compares fair bits with successive binary digits of the bias; it gives expected
time $O(1)$ when obtaining digit $i$ costs polynomial time in $i$. The finite expectation for
the stated charge model is proved here, not a construction of the source's probabilistic
Turing machine. -/
public theorem expected_charge_lt_top (d : ℕ → Fin 2) (c : ℕ → ℕ) (A k : ℕ)
    (hc : ∀ j, c j ≤ A * (j + 1) ^ k) :
    (∫⁻ u, ∑' j, {v | scan d v j = none}.indicator (fun _ ↦ (c j : ℝ≥0∞)) u ∂tapeLaw) < ⊤ := by
  rw [expected_charge]
  have hs := summable_pow_mul_geometric_of_norm_lt_one k (r := (2 : ℝ)⁻¹) (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hs
  have hb : Summable fun j : ℕ ↦ (A : ℝ) * (j+1 : ℕ) ^ k * (2 : ℝ)⁻¹ ^ j := by
    convert hshift.mul_left ((A : ℝ) * 2) using 1
    funext j
    simp [pow_succ]
    ring
  have hc' : Summable fun j : ℕ ↦ (c j : ℝ) * (2 : ℝ)⁻¹ ^ j :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hc j) hb
  convert hc'.tsum_ofReal_lt_top using 2
  funext j
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

end ProbabilityTheory.FirstUnequalDigit
