/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SecretaryWithAdvice
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm

/-!
# The classical secretary linear program

The objective, the prefix bound, feasibility and the value of the Buchbinder--Jain--Singh linear
program of the classical secretary problem, and the threshold hiring rule.
-/

@[expose] public section

namespace MathlibExt.Probability.SecretaryLP

open MathlibExt.Probability.SecretaryWithAdvice

/-- **The secretary LP weights each coordinate by its arrival position divided by $n$.** For a real
vector $x$ indexed by the $n$ arrivals, the objective is $\sum_{i=1}^n(i/n)x_i$, with positions
numbered from one.

Source: Dütting et al., *Secretaries with Advice*, arXiv:2011.06726v1, Figure 1 and equations
(4)–(5), specialised to Example 1 with $z_i=i x_i$. -/
public noncomputable def secretaryLPObjective (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) * x i

/-- **The secretary LP divides the remaining prefix mass by the current position.** For a real
vector $x$ and a one-based position $1\le i\le n$, the upper-bound function is
$b_i(x)=(1-\sum_{j=1}^{i-1}x_j)/i$.

Source: Dütting et al., *Secretaries with Advice*, arXiv:2011.06726v1, Figure 1 and equations
(4)–(5), specialised to Example 1 with $z_i=i x_i$. -/
public noncomputable def secretaryLPBound (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / ((i.val + 1 : ℕ) : ℝ)) * (1 - ∑ j ∈ Finset.univ.filter (fun j => j.val < i.val), x j)

/-- **Feasibility puts every coordinate between zero and its prefix bound.** Nonnegativity and the
constraint bound at every position.

Source: Dütting et al., *Secretaries with Advice*, arXiv:2011.06726v1, Figure 1 and equations
(4)–(5), specialised to Example 1 with $z_i=i x_i$. -/
public def secretaryLPFeasible (n : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ secretaryLPBound n x i

/-- **The classical secretary LP value is the supremum of its feasible objective values.** The
supremum of the LP objective over feasible vectors.

Source: Dütting et al., *Secretaries with Advice*, arXiv:2011.06726v1, Figure 1 and equations
(4)–(5), specialised to Example 1 with $z_i=i x_i$. -/
public noncomputable def secretaryLPValue (n : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ x : Fin n → ℝ, secretaryLPFeasible n x ∧ secretaryLPObjective n x = v}

open Classical in
/-- **Hire the first record at or after the cutoff, if one exists.** With threshold `t` (1-based),
hire the first candidate at position $\ge t$ that is best so far (largest rank among all arrivals
through the current one), or hire nobody if there is none. The rule is deterministic: it ignores the
random seed.

Source: Dütting et al., *Secretaries with Advice*, arXiv:2011.06726v1, §4 (source cutoffs from 1 to
$n$). -/
public noncomputable def thresholdPolicy {n : ℕ} {R : Type*} (t : ℕ) :
    Arrival n Unit × R → Option (Fin n) := fun z =>
  if h : (Finset.univ.filter (fun i : Fin n =>
      t ≤ i.val + 1 ∧ ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i)).Nonempty
  then some ((Finset.univ.filter (fun i : Fin n =>
      t ≤ i.val + 1 ∧ ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i)).min' h)
  else none

end MathlibExt.Probability.SecretaryLP
