/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.RelSeries
public import MathlibExt.GroupTheory.ZassenhausButterfly

/-!
# Schreier refinement theorem
-/

namespace WantedExt.GroupTheory.SchreierRefinementWanted

/-- **Schreier refinement theorem.** Let $G$ be a group. A subnormal series is a finite
chain $G = G_0 \supseteq \cdots \supseteq G_n = 1$ with each $G_{i+1}$ normal in $G_i$;
repeated terms are allowed, and its factors are $G_i/G_{i+1}$. A refinement is a subnormal
series containing every original term. Two series are equivalent when there is a bijection
between their nontrivial factor occurrences under which corresponding factors are isomorphic.
Any two subnormal series of $G$ have equivalent refinements. The same holds for normal series,
whose terms are all normal in $G$, with refinements that are normal series.

Sources: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 6, "Subnormal Series", p. 87,
https://www.jmilne.org/math/CourseNotes/GT.pdf; R. Gardner, *Modern Algebra*, Section II.8,
Lemma II.8.8 and Theorem II.8.10,
https://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf. -/
public theorem_wanted schreier_refinement (G : Type*) [Group G] (normal : Bool) :
    let r : SetRel (Subgroup G) (Subgroup G) :=
      {p | p.2 ≤ p.1 ∧ (p.2.subgroupOf p.1).Normal}
    let Series := {S : RelSeries r // S.head = ⊤ ∧ S.last = ⊥ ∧
      (normal = true → ∀ i : Fin (S.length + 1), (S i).Normal)}
    let factor := fun (S : Series) (i : Fin S.val.length) =>
      S.val i.castSucc ⧸ (S.val i.succ).subgroupOf (S.val i.castSucc)
    let nontrivial := fun (S : Series) =>
      {i : Fin S.val.length // Nontrivial (factor S i)}
    ∀ S T : Series, ∃ S' T' : Series,
      (∀ i : Fin (S.val.length + 1), ∃ j : Fin (S'.val.length + 1), S'.val j = S.val i) ∧
      (∀ i : Fin (T.val.length + 1), ∃ j : Fin (T'.val.length + 1), T'.val j = T.val i) ∧
      ∃ e : nontrivial S' ≃ nontrivial T', ∀ i : nontrivial S',
        letI := (S'.val.step i.val).2
        letI := (T'.val.step (e i).val).2
        Nonempty (factor S' i.val ≃* factor T' (e i).val)

end WantedExt.GroupTheory.SchreierRefinementWanted
