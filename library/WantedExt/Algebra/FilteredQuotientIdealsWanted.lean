/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import MathlibExt.Algebra.Category.ModuleCat.ExactFilteredColimits

@[expose] public section

open CategoryTheory

universe u v

namespace WantedExt.Algebra.FilteredQuotientIdealsWanted

/-- **Quotients by compatible ideals in a filtered diagram.** Let $(R_j)_{j\in J}$ be
a diagram of commutative rings with identity and unital transition maps, indexed by a nonempty
small filtered category, with colimit $L$ and structure maps $\iota_j:R_j\to L$.
Suppose ideals $A_j\subseteq R_j$ satisfy $R(f)(A_j)\subseteq A_k$ for every $f:j\to k$.
Then $A=\bigcup_j\iota_j(A_j)$ is an ideal of $L$. There is a quotient diagram $Q$, with natural
maps $q_j:R_j\to Q_j$ and isomorphisms $\alpha_j:Q_j\cong R_j/A_j$ such that
$\alpha_j\circ q_j$ is the quotient projection. The induced comparison is an isomorphism
$\Phi:\varinjlim_j Q_j\cong L/A$, characterized by
$\Phi(\kappa_j(q_j(a)))=\iota_j(a)+A$ for every $a\in R_j$, where $\kappa_j$ are the colimit maps.

Source: A. Altman and S. Kleiman, *A Term of Commutative Algebra*, edition of 1 September 2013,
solution to Exercise (7.15), p. 184, and Exercise (7.16) and its solution, pp. 46 and 184,
https://web.mit.edu/18.705/www/13Ed.pdf. -/
theorem_wanted quotientsByCompatibleIdeals
    (J : Type u) [SmallCategory J] [IsFiltered J]
    (R : J ⥤ CommRingCat.{max u v})
    (A : (j : J) → Ideal (R.obj j))
    (hA : ∀ {j k : J} (f : j ⟶ k) (a : R.obj j),
      a ∈ A j → R.map f a ∈ A k) :
    let L := CommRingCat.FilteredColimits.colimit R
    let ι := (CommRingCat.FilteredColimits.colimitCocone R).ι
    ∃ I : Ideal L,
      (∀ x : L, x ∈ I ↔ ∃ (j : J) (a : R.obj j), a ∈ A j ∧ ι.app j a = x) ∧
      ∃ (Q : J ⥤ CommRingCat.{max u v}) (q : R ⟶ Q)
        (e : ∀ j : J, Q.obj j ≅ CommRingCat.of ((R.obj j) ⧸ A j)),
        (∀ j : J, q.app j ≫ (e j).hom = CommRingCat.ofHom (Ideal.Quotient.mk (A j))) ∧
        ∃ E : CommRingCat.FilteredColimits.colimit Q ≅ CommRingCat.of (L ⧸ I),
          ∀ (j : J) (a : R.obj j),
            E.hom ((CommRingCat.FilteredColimits.colimitCocone Q).ι.app j (q.app j a)) =
              Ideal.Quotient.mk I (ι.app j a)

end WantedExt.Algebra.FilteredQuotientIdealsWanted
