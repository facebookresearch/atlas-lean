/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Order.Zorn

/-!
# Ideals maximal among those disjoint from a multiplicative subset

`Ideal.exists_maximal_disjoint_and_isPrime`: for a commutative ring `R`, a submonoid `S` of `R`
and an ideal `𝔞` of `R` disjoint from `S`, the ideals containing `𝔞` and disjoint from `S` have a
maximal element under inclusion, and every such maximal element is a prime ideal.
-/

public section

namespace Ideal

/-- **Ideals maximal among those disjoint from a multiplicative subset are prime.** Let $R$ be a
commutative ring with identity, let $S \subseteq R$ be a multiplicative subset, that is, $1 \in S$
and $xy \in S$ whenever $x, y \in S$, and let $\mathfrak a$ be an ideal of $R$ with
$\mathfrak a \cap S = \emptyset$. Let $\Sigma$ be the set of ideals $\mathfrak b$ of $R$ with
$\mathfrak a \subseteq \mathfrak b$ and $\mathfrak b \cap S = \emptyset$, ordered by inclusion.
Then $\Sigma$ has a maximal element, and every maximal element of $\Sigma$ is a prime ideal of $R$.

The primality of the maximal elements is a specialization of `Ideal.isPrime_of_maximally_disjoint`;
the existence of a maximal element is Zorn's lemma in the form `zorn_le_nonempty₀`, applied as in
the proof of `Ideal.exists_le_prime_disjoint`.

Source: as stated on the repository page [Ideals maximal among those disjoint from a multiplicative
subset are prime](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/ideals-maximal-disjoint-from-multiplicative-set.md),
which credits [Allen Altman and Steven Kleiman, *A Term of Commutative Algebra* (Proposition
(3.12), pp. 12–13, with multiplicative subsets as in Definition (2.1), p. 7)][altman2013term]
(not read; unverified) and [J. S. Milne, *A Primer of Commutative Algebra* (Section 2,
Proposition 2.2, p. 5)][milne2020primer] (not read; unverified). -/
theorem exists_maximal_disjoint_and_isPrime {R : Type*} [CommRing R] (S : Submonoid R)
    (𝔞 : Ideal R) (h𝔞 : Disjoint (𝔞 : Set R) S) :
    (∃ 𝔟 : Ideal R, Maximal (fun 𝔟 : Ideal R => 𝔞 ≤ 𝔟 ∧ Disjoint (𝔟 : Set R) S) 𝔟) ∧
      ∀ 𝔟 : Ideal R, Maximal (fun 𝔟 : Ideal R => 𝔞 ≤ 𝔟 ∧ Disjoint (𝔟 : Set R) S) 𝔟 →
        𝔟.IsPrime := by
  refine ⟨?_, fun 𝔟 h𝔟 => isPrime_of_maximally_disjoint 𝔟 S h𝔟.1.2 fun J h𝔟J hJ =>
    h𝔟J.not_ge (h𝔟.2 ⟨h𝔟.1.1.trans h𝔟J.le, hJ⟩ h𝔟J.le)⟩
  have ⟨p, h𝔞p, hp⟩ := zorn_le_nonempty₀ {p : Ideal R | Disjoint (p : Set R) S}
    (fun c hc hc' x hx => ?_) 𝔞 h𝔞
  · exact ⟨p, ⟨h𝔞p, hp.1⟩, fun q hq hpq => hp.2 hq.2 hpq⟩
  -- A nonempty chain of ideals disjoint from `S` is bounded by its supremum, an element of which
  -- lies in one ideal of the chain.
  refine ⟨sSup c, Set.disjoint_left.mpr fun y hy hyS => ?_, fun _ => le_sSup⟩
  obtain ⟨q, hqc, hyq⟩ := (Submodule.mem_sSup_of_directed ⟨x, hx⟩ hc'.directedOn).mp hy
  exact Set.disjoint_left.mp (hc hqc) hyq hyS

end Ideal
