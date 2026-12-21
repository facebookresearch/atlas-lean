/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Analysis.GeometricSequencesL1Wanted

/-- **Uncountably many linearly independent geometric sequences in $\ell^1$.** In the separable
complex Banach space $\ell^1(\mathbb{N})$, the geometric sequences $v_r = (1, r, r^2, \ldots)$,
for real $0 < r < 1$, form an uncountable family that is linearly independent over $\mathbb{C}$.
The claim concerns finite linear relations only, not norm convergence of infinite series of
these vectors.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS
Graduate Studies in Mathematics 157 (2014), Problem 0.11, p. 20 (the geometric-sequence
construction, with the finite Vandermonde test as its hint); see (0.21), p. 14, for the complex
sequence space, and the separability example on p. 18.
https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=32 -/
theorem_wanted geometric_sequences_linearIndependent :
    ∃ v : ↥(Set.Ioo (0 : ℝ) 1) → ↥(lp (fun _ : ℕ => ℂ) 1),
      (∀ r n, v r n = ((r.val ^ n : ℝ) : ℂ)) ∧
        LinearIndependent ℂ v ∧ Uncountable ↥(Set.Ioo (0 : ℝ) 1)

end WantedExt.Analysis.GeometricSequencesL1Wanted
