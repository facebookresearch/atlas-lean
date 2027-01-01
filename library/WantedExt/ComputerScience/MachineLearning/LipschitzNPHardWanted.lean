/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.SemialgebraicInstance
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # NP-hardness of computing exact Lipschitz constants of ReLU networks

Target of this file: deciding whether the Euclidean Lipschitz constant of a two-layer feedforward
ReLU network $f(x) = W_2\,\mathrm{ReLU}(W_1 x)$ exceeds a given bound is NP-hard under
polynomial-time many-one reductions. This is a statement about a yes/no question, not about the
optimization problem of computing the constant; an algorithm that computes the constant exactly and
compares it with the bound also answers the question, which is why the certified verification
literature settles for tractable upper bounds such as the layerwise spectral-norm product and
LipSDP.

The source's own problem, LIP-CST, asks whether the constant is at most the bound. It is defined
here as `lipCstDec`, beside the strict question `lipCstExceedsDec` that the target is about.

Encoding: an instance is a triple of dimensions, the two weight matrices as lists of rows of
rationals, and the rational bound, decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Bitstrings that do not decode, and instances whose matrices
do not have the stated shape or whose bound is negative, are no-instances.

## References

* A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
  efficient estimation*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018),
  3839–3848, Problem 1 (LIP-CST) and Theorem 2.
-/

@[expose] public section

namespace WantedExt.ComputerScience.MachineLearning.LipschitzNPHardWanted

open MetaMathlibExt

/-- An instance of the Lipschitz-constant decision problem: the dimensions $(d_0, d_1, d_2)$, the
weight matrices $W_1$ and $W_2$ as lists of rows of rationals, and the bound $\ell$. -/
abbrev LipInstance : Type := (ℕ × ℕ × ℕ) × List (List ℚ) × List (List ℚ) × ℚ

namespace LipInstance

/-- The dimensions of an instance. -/
def dims (i : LipInstance) : ℕ × ℕ × ℕ := i.1

/-- An instance is well formed when $W_1$ is a $d_1 \times d_0$ matrix of rationals, $W_2$ is a
$d_2 \times d_1$ one, and the bound is nonnegative. -/
def WellFormed (i : LipInstance) : Prop :=
  i.2.1.length = i.1.2.1 ∧ (∀ r ∈ i.2.1, r.length = i.1.1) ∧
    i.2.2.1.length = i.1.2.2 ∧ (∀ r ∈ i.2.2.1, r.length = i.1.2.1) ∧ 0 ≤ i.2.2.2

/-- The entry of a list of rows, read as a real matrix; entries outside the list are `0`. -/
def entry (rows : List (List ℚ)) (a b : ℕ) : ℝ :=
  ((rows.getD a []).getD b 0 : ℚ)

/-- The map of the instance, $f(x) = W_2\,\mathrm{ReLU}(W_1 x)$, on Euclidean space. -/
noncomputable def map (i : LipInstance) (x : EuclideanSpace ℝ (Fin i.1.1)) :
    EuclideanSpace ℝ (Fin i.1.2.2) :=
  (WithLp.equiv 2 _).symm fun k : Fin i.1.2.2 =>
    ∑ j : Fin i.1.2.1, entry i.2.2.1 k j *
      max 0 (∑ n : Fin i.1.1, entry i.2.1 j n * (WithLp.equiv 2 _ x) n)

/-- The Lipschitz inequality for the decoded map: $\|f(x) - f(y)\|_2 \le \ell\,\|x - y\|_2$ for all
$x, y$. For a well-formed instance it is equivalent to $\mathrm{Lip}_2(f) \le \ell$, where
$\mathrm{Lip}_2(f)$ is the supremum of $\|f(x) - f(y)\|_2 / \|x - y\|_2$ over $x \ne y$, and $0$
on a one-point space ($d_0 = 0$). It also holds for some instances that are not well formed, such as
the dimensions $(0, 0, 0)$ with empty matrices and $\ell = -1$. -/
def Feasible (i : LipInstance) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin i.1.1), ‖i.map x - i.map y‖ ≤ (i.2.2.2 : ℝ) * ‖x - y‖

end LipInstance

open Classical in
/-- **LIP-CST as a decision problem.** It accepts a bitstring exactly when the string decodes,
under the canonical bitstring encoding of instances $((d_0, d_1, d_2), W_1, W_2, \ell)$, to a
well-formed instance whose network $f(x) = W_2\,\mathrm{ReLU}(W_1 x)$ satisfies
$\mathrm{Lip}_2(f) \le \ell$; it rejects every bitstring that does not decode to an instance.

Source: A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
efficient estimation*, NeurIPS 31 (2018), 3839–3848, Problem 1. -/
noncomputable def lipCstDec : ComplexityTheory.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := LipInstance) x with
  | some i => decide (i.WellFormed ∧ i.Feasible)
  | none => false

open Classical in
/-- **Strict exceedance of the LIP-CST bound, as a decision problem.** It accepts a bitstring
exactly when the string decodes, under the canonical bitstring encoding of instances
$((d_0, d_1, d_2), W_1, W_2, \ell)$, to a well-formed instance whose network
$f(x) = W_2\,\mathrm{ReLU}(W_1 x)$ satisfies $\mathrm{Lip}_2(f) > \ell$. It rejects every other
bitstring: those that do not decode to an instance, the instances that are not well formed, and
those with $\mathrm{Lip}_2(f) \le \ell$. On well-formed instances its answer is the opposite of the
answer of `lipCstDec`; every other bitstring is rejected by both. -/
noncomputable def lipCstExceedsDec : ComplexityTheory.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := LipInstance) x with
  | some i => decide (i.WellFormed ∧ ¬ i.Feasible)
  | none => false

/-- **Deciding whether the Lipschitz constant of a two-layer ReLU network exceeds a bound is
NP-hard.** Given rational matrices $W_1 \in \mathbb Q^{d_1 \times d_0}$ and
$W_2 \in \mathbb Q^{d_2 \times d_1}$ and a rational bound $\ell \ge 0$, deciding whether the network
$f(x) = W_2\,\mathrm{ReLU}(W_1 x)$ has Euclidean Lipschitz constant
$$\mathrm{Lip}_2(f) = \sup_{x \ne y} \frac{\|f(x) - f(y)\|_2}{\|x - y\|_2} > \ell$$
is NP-hard: every decision problem in NP has a polynomial-time many-one reduction
(`Cslib.Complexity.PolyManyOneRed`) to `lipCstExceedsDec`. Membership in NP is not claimed, and the
source does not claim it either.

The source asks whether $\mathrm{Lip}_2(f) \le \ell$, which is `lipCstDec`, and derives the hardness
from maximizing a convex quadratic form over a hypercube. There a large maximum makes the constant
exceed $\ell$, so a reduction that carries yes-answers to yes-answers ends at the question stated
here.

**The original question.** Does many-one NP-hardness also hold for the at-most language
`lipCstDec`, which asks whether
$$\mathrm{Lip}_2(f) = \sup_{x \ne y} \frac{\|f(x) - f(y)\|_2}{\|x - y\|_2} \le \ell$$
holds? The statement below does not assert it. The two languages have opposite answers on
well-formed instances, and a many-one reduction has to keep the answers, so the hardness of one does
not follow by reversing the answers of the other. It does not follow either from the fact that an
exact computation of $\mathrm{Lip}_2(f)$ answers both questions.

The page states the problem for rational matrices, so that an instance is a finite object; the
source states it for real ones. The decision problem is phrased with the Lipschitz bound
$\|f(x) - f(y)\| \le \ell\,\|x - y\|$ for all $x, y$ (`LipInstance.Feasible`), which for
$\ell \ge 0$ fails exactly when the supremum defining $\mathrm{Lip}_2(f)$ exceeds $\ell$.

Source: A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
efficient estimation*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018),
3839–3848, Problem 1 (LIP-CST) and Theorem 2. -/
public theorem_wanted lipCstExceeds_npHard : Cslib.Complexity.NPHard lipCstExceedsDec

end WantedExt.ComputerScience.MachineLearning.LipschitzNPHardWanted
