/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import MathlibExt.Analysis.Sequences.OneBasedRealSequence
public import MathlibExt.Data.Nat.Digits.Reverse
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity

/-! # Radical inverse and the van der Corput sequence -/

@[expose] public section

namespace Nat

/-- **Radical inverse.** For a base $b \ge 2$ and a natural number $i$ with $m$ base-$b$ digits,
$\phi_b(i)$ is the integer obtained by reversing those digits, divided by $b^m$ in $\mathbb R$.
The length $m$ counts the original digits, including any trailing zeros, and is zero for $i=0$.

Source: J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo
way*, Acta Numerica 22 (2013), 133–288, author copy
<https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf>,
§2.3, Definition 2.2 and Example 2.3, p. 141 (not read; unverified). -/
noncomputable def radicalInverse (b i : ℕ) : ℝ :=
  (reverseDigits b i : ℝ) / (b : ℝ) ^ (b.digits i).length

/-- The radical inverse of zero is zero in every base. -/
@[simp] theorem radicalInverse_zero (b : ℕ) : radicalInverse b 0 = 0 := by
  simp [radicalInverse, reverseDigits]

/-- In base $b \ge 2$, the digit of $i$ at position $k$, counted from the right starting at zero,
contributes $d_k/b^{k+1}$ to the radical inverse. The sum runs over the digits of $i$. -/
theorem radicalInverse_eq_sum {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    radicalInverse b i = ∑ k ∈ Finset.range (b.digits i).length,
      ((b.digits i).getD k 0 : ℝ) / (b : ℝ) ^ (k + 1) := by
  unfold radicalInverse reverseDigits
  generalize b.digits i = l
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [ofDigits_reverse_cons, cast_add, cast_mul, cast_pow, List.length_cons,
      pow_succ, add_div, mul_div_mul_left _ _ (by positivity), div_mul_eq_div_div, ih,
      Finset.sum_div, Finset.sum_range_succ']
    simp [List.getD_eq_getElem?_getD, div_div, pow_succ]

/-- For $b \ge 2$, extending the base-$b$ digits of $i$ by zeros gives a series
$\sum_{k \ge 0} d_k/b^{k+1}$ with sum $\phi_b(i)$. -/
theorem hasSum_radicalInverse {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    HasSum (fun k ↦ ((b.digits i).getD k 0 : ℝ) / (b : ℝ) ^ (k + 1))
      (radicalInverse b i) := by
  rw [radicalInverse_eq_sum hb]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [List.getD_eq_default _ _ (by simpa using hk), cast_zero, zero_div]

/-- For $b \ge 2$, the radical inverse of every natural number lies in $[0,1)$. -/
theorem radicalInverse_mem_Ico {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    radicalInverse b i ∈ Set.Ico (0 : ℝ) 1 := by
  have h := ofDigits_lt_base_pow_length (l := (b.digits i).reverse) hb
    (fun _ hd ↦ digits_lt_base hb (List.mem_reverse.mp hd))
  rw [List.length_reverse] at h
  unfold radicalInverse reverseDigits
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast h

/-- **Van der Corput sequence.** In base $b \ge 2$, the term with index $i$ starting at zero
is the radical inverse $\phi_b(i)$.

Source: J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo
way*, Acta Numerica 22 (2013), 133–288, author copy
<https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf>,
§2.3, Definition 2.2 and Example 2.3, p. 141 (not read; unverified). -/
noncomputable def vanDerCorput (b i : ℕ) : ℝ :=
  radicalInverse b i

/-- **One-based van der Corput sequence.** In base $b \ge 2$, the term at positive index $i$
is $\phi_b(i-1)$.

Source: H. Faure and C. Lemieux, *Low-discrepancy sequences: Atanassov's methods revisited*,
Mathematics and Computers in Simulation 132 (2017), 236–256, publisher's in-press version
on the author's page <https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf>,
§1, p. 2, the van der Corput sequence with indices that start at one (not read; unverified). -/
noncomputable def vanDerCorputOneBased (b : ℕ) : Real.OneBasedSequence :=
  Real.OneBasedSequence.equivNat.symm (vanDerCorput b)

/-- The term at one-based index $i+1$ equals the term at zero-based index $i$. -/
@[simp] theorem vanDerCorputOneBased_succ (b i : ℕ) :
    vanDerCorputOneBased b i.succPNat = vanDerCorput b i :=
  Real.OneBasedSequence.equivNat_symm_apply (vanDerCorput b) i.succPNat

end Nat
