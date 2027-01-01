/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Probability.PCTLChecker

@[expose] public section

namespace Cslib.ComputerScience.ThresholdAtomGadget

/-- **Nonnegative affine form.** On two disjoint blocks of $n$ and $m$ variables, the
coefficients $c,p_1,\ldots,p_n,q_1,\ldots,q_m\in\mathbb N$ specify the polynomial
$c+\left(\sum_{j=1}^{n}p_jx_j\right)+\left(\sum_{k=1}^{m}q_ky_k\right)$. -/
structure AffineForm (n m : ℕ) where
  /-- **Constant term.** The value $c$ at the all-zero valuation. -/
  constTerm : ℕ
  /-- **First-block coefficients.** The coefficient of $x_j$ is $p_j$. -/
  xCoeff : Fin n → ℕ
  /-- **Second-block coefficients.** The coefficient of $y_k$ is $q_k$. -/
  yCoeff : Fin m → ℕ

/-- **Threshold-gadget atom.** An atom is either $x_j\mid y_k$ with one index in each
block, or $f(x,y)\bowtie g(x,y)$ with two nonnegative affine forms and an allowed
comparison sign $\bowtie$. -/
inductive Atom (n m : ℕ) where
  /-- **Divisibility atom.** The atom $x_j\mid y_k$ asserts that
  $x_jq=y_k$ for some $q\in\mathbb N$. -/
  | divides (j : Fin n) (k : Fin m)
  /-- **Comparison atom.** The atom $f(x,y)\bowtie g(x,y)$ compares the values of
  the two forms in the indicated order. -/
  | cmp (f : AffineForm n m) (op : Cslib.Probability.Cmp) (g : AffineForm n m)

end Cslib.ComputerScience.ThresholdAtomGadget
