/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite-index subgroups of Aut(Fₙ) with positive b₁ [AMR-109-0273]

UnsolvedMath record `AMR-109-0273`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Source: Farb, Problems on Mapping Class Groups and Related Topics,
Question 2.5, PDF p. 330.

Resolution: the universal statement below is false at `n = 5`.
Kaluba–Nowak–Ozawa (Math. Ann. 375 (2019), 1169–1191, Corollary 2)
proved that `Aut(F₅)` has Kazhdan's property (T). Property (T) passes
to finite-index subgroups (the problem list, before Question 2.5;
Bekka–de la Harpe–Valette, Kazhdan's Property (T), Introduction, p. 5),
and a countable group with property (T) has finite abelianization
(ibid.), so no finite-index subgroup of `Aut(F₅)` has positive first
Betti number.
-/
module

import MathlibExt.GroupTheory.NielsenLengths.Limits
import MathlibExt.GroupTheory.NielsenLengths.Interface
import MathlibExt.GroupTheory.NielsenLengths.Evaluation
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Failure of the universal positive first Betti number conjecture

The cited resolution uses rank five. Here we prove the negation of the
universal statement without identifying a particular rank. If the proposed
subgroups existed at every rank `n + 10`, they would give normalized
displacements with a common limit on short Nielsen words. Its star
equations, disjoint suffix identity and positive kernel on triples
contradict the integer bounds in `NielsenLengths.Evaluator.incompatible`.
-/

@[expose] public section

namespace MathlibExt.Topology.AutFnFiniteIndexPositiveBettiWanted

/-!
[AMR-109-0273] Farb Question 2.5.
Source: Farb, Problems on Mapping Class Groups and Related Topics,
Question 2.5, PDF p. 330,
`https://www.math.uchicago.edu/~farb/papers/mcgbook.pdf`.

Clause list (every item below appears in the formal text below):
1. `n` ranges over natural numbers (rank of the free group).
2. Numeric threshold `n > 3` (equivalently `3 < n`), copied exactly.
3. `F_n` is the free group on `n` generators.
4. `Aut(F_n)` is the automorphism group of `F_n`.
5. The witness is a subgroup of `Aut(F_n)`.
6. That subgroup has finite index.
7. That subgroup has positive first Betti number (ℤ-rank of its
   abelianization).
8. Status: resolved false (`conjecture_refuted` below).
-/

/-- **First Betti number of a group.** The first Betti number of a group $G$ is the rank, as a
cardinal, of its abelianization $G^{\mathrm{ab}}$ viewed as a $\mathbb{Z}$-module.

Source: [AMR-109-0273] (Question 2.5, PDF p. 330). -/
noncomputable def firstBettiRank (G : Type*) [Group G] : Cardinal :=
  Module.rank ℤ (Additive (Group.Abelianization G))

/-- **Farb's positive first Betti number question for $\mathrm{Aut}(F_n)$.** The proposition that
for every natural number $n > 3$, the automorphism group $\mathrm{Aut}(F_n)$ of the free group
$F_n$ on $n$ generators has a finite-index subgroup $H$ whose first Betti number, the
$\mathbb{Z}$-rank of the abelianization of $H$, is positive.

Source: Farb Question 2.5 [AMR-109-0273] (PDF p. 330). -/
def conjecture : Prop :=
  ∀ (n : ℕ), 3 < n →
    ∃ (H : Subgroup (MulAut (FreeGroup (Fin n)))),
      H.FiniteIndex ∧ 0 < firstBettiRank ↥H

/--
**Some $\mathrm{Aut}(F_n)$ with $n > 3$ has no finite-index subgroup of positive first Betti
number.** It is not the case that for every natural number $n > 3$ the automorphism group
$\mathrm{Aut}(F_n)$ of the free group $F_n$ on $n$ generators has a finite-index subgroup $H$ whose
first Betti number, the $\mathbb{Z}$-rank of the abelianization of $H$, is positive.

Resolved false: Kaluba-Nowak-Ozawa proved that Aut(F5) has Kazhdan's property (T) (Math. Ann.
375 (2019), 1169-1191, Corollary 2). Every
finite-index subgroup of Aut(F5) therefore has property (T) (the problem list, in the
paragraph before Question 2.5 (Bridson-Vogtmann, Farb (ed.), Chapter 20, Section 2.2, PDF p.
330), and Bekka-de la Harpe-Valette
(Kazhdan's Property (T), Introduction, p. 5)), so every finite-index subgroup of Aut(F5)
has finite abelianization and first Betti
number 0, and the n = 5 instance refutes the universal claim over n > 3. Source: M. Kaluba, P.
W. Nowak, N. Ozawa, Aut(F5) has property (T), Math. Ann. 375 (2019), no. 3-4, 1169-1191,
https://arxiv.org/abs/1712.07167; B. Bekka, P. de la Harpe, A. Valette, Kazhdan's Property (T),
New Mathematical Monographs 11, Cambridge University Press, 2008, Introduction, p. 5,
https://assets.cambridge.org/97805218/87205/excerpt/9780521887205_excerpt.pdf. Moved from
`OpenConjectures/Topology/AutFnFiniteIndexPositiveBetti`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  have aux (n : ℕ) : ∃ (Ω : Type) (_ : Fintype Ω)
      (d : NielsenLengths.Displacement (MulAut (FreeGroup (Fin (n + 10))))
        (EuclideanSpace ℝ Ω)), NielsenLengths.Normalized d := by
    obtain ⟨H,hi,hb⟩ := h (n + 10) (by omega)
    obtain ⟨Ω,i,d,free⟩ := NielsenLengths.induce H hb
    exact ⟨Ω,i,NielsenLengths.normalize d free⟩
  choose Ω i d hn using aux
  let s : NielsenLengths.Sequence := ⟨Ω,i,d,hn⟩
  obtain ⟨l,D,lim,inv,bound,zero,one⟩ := s.extract
  obtain ⟨apart,eq⟩ := NielsenLengths.Sequence.apart_and_equations lim
  exact NielsenLengths.Evaluator.incompatible D inv bound zero one eq
    (NielsenLengths.Sequence.form_of_apart lim apart)

end MathlibExt.Topology.AutFnFiniteIndexPositiveBettiWanted
