/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.PNat.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace WantedExt.Analysis.RationalPolePotentialWanted

/-- **Potential with inverse-square-root poles at rational points.**
For an enumeration $(r_j)_{j\ge1}$ of $\mathbb Q\cap(0,1)$, define
$q\in L^1(0,1)$ by
$q=\lim_{n\to\infty}\sum_{j=1}^n 2^{-j}|\,\cdot-r_j|^{-1/2}$,
where the limit is in $L^1$ with respect to Lebesgue measure.

Source: Gerald Teschl,
[*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=186),
2nd ed., AMS Graduate Studies in Mathematics 157, §6.5, opening example, p. 174. -/
def_wanted potential (r : ℕ+ ≃ {a : ℚ // a ∈ Set.Ioo 0 1}) :
    {q : Lp ℝ 1 (volume.restrict (Set.Ioo (0 : ℝ) 1)) //
      ∃ s : ℕ+ → Lp ℝ 1 (volume.restrict (Set.Ioo (0 : ℝ) 1)),
        (∀ n : ℕ+, ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          (s n : ℝ → ℝ) x =
            ∑ j ∈ Finset.Icc (1 : ℕ+) n,
              ((2 : ℝ) ^ (j : ℕ))⁻¹ / Real.sqrt |x - ((r j).val : ℝ)|) ∧
        Tendsto s atTop (𝓝 q)}

end WantedExt.Analysis.RationalPolePotentialWanted
