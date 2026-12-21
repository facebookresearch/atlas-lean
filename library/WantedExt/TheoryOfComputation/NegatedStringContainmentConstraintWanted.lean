/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.DFA

@[expose] public section

namespace WantedExt.TheoryOfComputation.NegatedStringContainmentConstraintWanted

/-- **Negated string containment constraint.** Fix a finite nonempty alphabet $\Sigma$ and a finite
set $X$ of string variables. A term is a word over $X \cup \Sigma$; an assignment
$\sigma : X \to \Sigma^*$ extends to terms by fixing letters and respecting concatenation. For
terms $N$ (the needle) and $H$ (the haystack), $\neg\mathrm{Contains}(N,H)$ holds under $\sigma$
exactly when there are no $u, v \in \Sigma^*$ with $\sigma(H) = u\,\sigma(N)\,v$. The basic
fragment is $\neg\mathrm{Contains}(N,H) \wedge \bigwedge_{x \in X} x \in L_x$ with each
$L_x \subseteq \Sigma^*$ regular. The finiteness and
nonemptiness of $\Sigma$, the finiteness of $X$, and the regularity of each $L_x$ are the source's
setting; the definition does not use them.

Source: Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment
is decidable", 50th International Symposium on Mathematical Foundations of Computer Science
(MFCS 2025), LIPIcs 345, Article 56, 2025, doi:10.4230/LIPIcs.MFCS.2025.56; read in technical
report arXiv:2506.22061v2: Section 2, "Words", "Languages", and "The $\neg\mathrm{Contains}$
constraint". -/
public def_wanted negatedStringContainmentConstraint (α : Type*) (X : Type*)
    [_hfinα : Fintype α] [_hneα : Nonempty α] [_hfinX : Fintype X] (N H : List (X ⊕ α))
    (L : X → Language α) (_hreg : ∀ x, (L x).IsRegular) :
    { S : (X → List α) → Prop //
      ∀ σ, S σ ↔
        ¬ (N.flatMap (fun | .inl x => σ x | .inr a => [a]) <:+:
          H.flatMap (fun | .inl x => σ x | .inr a => [a])) ∧
        ∀ x, σ x ∈ L x }

end WantedExt.TheoryOfComputation.NegatedStringContainmentConstraintWanted
