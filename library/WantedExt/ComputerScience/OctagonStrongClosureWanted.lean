/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.StaticAnalysis.OctagonStrongClosure
public import Mathlib.Basic.Real.Basic

/-!
# Strong closure is a normal form for octagons

Miné's theorems on the strong closure over $\mathbb{Q}$ and $\mathbb{R}$: for a coherent matrix
whose octagon is nonempty, the matrices equal to their strong closure are exactly the strongly
closed ones, the strong closure attains each of its finite bounds on the octagon, it is the least
coherent matrix with the same octagon, and it decides inclusion and equality of octagons. That
the strong closure is coherent and has the same octagon is also proved in
`CSLibExt.Languages.StaticAnalysis.OctagonStrongClosure` (`IsCoherent.strongClosure` and
`octagonDomain_strongClosure`).

## References

* [A. Miné, *The Octagon Abstract Domain* (§V.C, Theorem 4, and §VI.A, Theorem 5)][mine2001octagon]
-/

namespace Cslib.StaticAnalysis

/-- **Strong closure is a normal form for octagons.** Let $\mathbb{I}$ be $\mathbb{Q}$ or
$\mathbb{R}$. Let $m$ be a coherent matrix with entries in $\mathbb{I} \cup \{+\infty\}$, indexed
by the $2n$ signed forms of $n$ variables, whose octagon $D^+(m)$ (`octagonDomain`) is nonempty,
and let $m^\bullet$ be its strong closure (`strongClosure`). For an assignment $s$, write
$\hat s$ for its signed extension, with values $s_k$ and $-s_k$ at the positive and negative forms
of $v_k$. Then:
1. $m = m^\bullet$ if and only if $m$ is strongly closed (`IsStronglyClosed`);
2. (saturation) for all $i, j$ with $m^\bullet_{ij}$ finite there is $s \in D^+(m)$ with
   $\hat s_j - \hat s_i = m^\bullet_{ij}$;
3. (normal form) $m^\bullet$ is the least coherent matrix, for the pointwise order, among those
   with the same octagon as $m$: it is coherent, $D^+(m^\bullet) = D^+(m)$, and
   $m^\bullet_{ij} \le b_{ij}$ for all $i, j$ and every coherent $b$ with $D^+(b) = D^+(m)$;
4. (inclusion and equality) for every coherent $b$ whose octagon is nonempty,
   $D^+(m) \subseteq D^+(b)$ if and only if $m^\bullet_{ij} \le b_{ij}$ for all $i, j$, and
   $D^+(m) = D^+(b)$ if and only if $m^\bullet = b^\bullet$.

Source: [A. Miné, *The Octagon Abstract Domain* (§V.C, Theorem 4, and §VI.A,
Theorem 5)][mine2001octagon], for $\mathbb{I} \ne \mathbb{Z}$, that is, $\mathbb{Q}$ or
$\mathbb{R}$. -/
theorem_wanted octagon_strongClosure_normalForm (n : ℕ) :
    (∀ m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℚ), IsCoherent m →
      (octagonDomain m).Nonempty →
      (m = strongClosure m ↔ IsStronglyClosed m) ∧
      (∀ i j (a : ℚ), strongClosure m i j = ↑a → ∃ s ∈ octagonDomain m,
        (if j.2 then -s j.1 else s j.1) - (if i.2 then -s i.1 else s i.1) = a) ∧
      (IsCoherent (strongClosure m) ∧ octagonDomain (strongClosure m) = octagonDomain m ∧
        ∀ b : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℚ), IsCoherent b →
          octagonDomain b = octagonDomain m → ∀ i j, strongClosure m i j ≤ b i j) ∧
      ∀ b : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℚ), IsCoherent b →
        (octagonDomain b).Nonempty →
        (octagonDomain m ⊆ octagonDomain b ↔ ∀ i j, strongClosure m i j ≤ b i j) ∧
        (octagonDomain m = octagonDomain b ↔ strongClosure m = strongClosure b)) ∧
    (∀ m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℝ), IsCoherent m →
      (octagonDomain m).Nonempty →
      (m = strongClosure m ↔ IsStronglyClosed m) ∧
      (∀ i j (a : ℝ), strongClosure m i j = ↑a → ∃ s ∈ octagonDomain m,
        (if j.2 then -s j.1 else s j.1) - (if i.2 then -s i.1 else s i.1) = a) ∧
      (IsCoherent (strongClosure m) ∧ octagonDomain (strongClosure m) = octagonDomain m ∧
        ∀ b : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℝ), IsCoherent b →
          octagonDomain b = octagonDomain m → ∀ i j, strongClosure m i j ≤ b i j) ∧
      ∀ b : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℝ), IsCoherent b →
        (octagonDomain b).Nonempty →
        (octagonDomain m ⊆ octagonDomain b ↔ ∀ i j, strongClosure m i j ≤ b i j) ∧
        (octagonDomain m = octagonDomain b ↔ strongClosure m = strongClosure b))

end Cslib.StaticAnalysis
