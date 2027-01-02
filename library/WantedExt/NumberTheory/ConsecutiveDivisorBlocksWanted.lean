/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Finiteness of consecutive divisor blocks in a number ring (wanted)

Fix a number field `K` of degree `d` over `ℚ`. For every nonzero `f` in the ring of integers
of `K`, only finitely many `a` in that ring have `a + 1, a + 2, …, a + d` all dividing `f`.
-/

public section

namespace MathlibExt.NumberTheory.ConsecutiveDivisorBlocksWanted

open scoped NumberField

/-- **Finiteness of consecutive divisor blocks.** Fix a number field $K$ of degree
$d = [K : \mathbb Q]$, with ring of integers $\mathcal O_K$. For every nonzero
$f \in \mathcal O_K$, only finitely many $a \in \mathcal O_K$ satisfy $a + j \mid f$ for every
$j = 1, \ldots, d$, where $u \mid f$ means that $f = ub$ for some $b \in \mathcal O_K$.

Source: J. Koenigsmann, *Undecidability in number theory*, in *Model Theory in Algebra, Analysis
and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, 159–195 (not read;
unverified); read in arXiv:1309.0441v1, whose numbering is used: §2.3, the proof of
Theorem 2.13, p. 16, where it is used as a fact. -/
public theorem_wanted finite_setOf_forall_add_natCast_dvd (K : Type*) [Field K] [NumberField K]
    {f : 𝓞 K} (hf : f ≠ 0) :
    {a : 𝓞 K | ∀ j ∈ Finset.Icc 1 (Module.finrank ℚ K), a + (j : 𝓞 K) ∣ f}.Finite

end MathlibExt.NumberTheory.ConsecutiveDivisorBlocksWanted
