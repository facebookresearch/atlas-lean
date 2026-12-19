/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Languages.Language

/-!
# Right quotients of languages

The right quotient of `L` by `R` collects the words that can be extended on the right by a
word in `R` to obtain a word in `L`. Taking `R` to be the language of all words gives the
prefix closure of `L`. The definition and append-witness lemma come from
`CSLibExt.Computability.Languages.ContextFree.RightQuotient`; neither requires automata or
context-free grammars.

## References

* Joey Eremondi, Oscar H. Ibarra and Ian McQuillan, *On the Density of Context-Free and Counter
  Languages*, International Journal of Foundations of Computer Science 29(2), 2018, pp. 233–250,
  Section 2 (Definition 1 in arXiv:1903.03001v1), for prefix closure.
-/

@[expose] public section

namespace Cslib.Language

variable {T : Type*}

/-- **Right quotient of a language by a language.** For languages $L$ and $R$ over an alphabet $T$,
the right quotient of $L$ by $R$ is the language of all words $x$ over $T$ such that the
concatenation $xy$ lies in $L$ for some word $y \in R$. -/
def rightQuotientLang (L R : Language T) : Language T :=
  {x | ∃ y ∈ R, x ++ y ∈ L}

@[simp]
theorem mem_rightQuotientLang {L R : Language T} {x : List T} :
    x ∈ rightQuotientLang L R ↔ ∃ y ∈ R, x ++ y ∈ L :=
  Iff.rfl

/-- **Prefixes as a right quotient.** A word `w` belongs to the right quotient of `L` by all
words exactly when it is a prefix of some word of `L`. -/
theorem mem_rightQuotientLang_top_iff_prefix {α : Type*} {L : Language α} {w : List α} :
    w ∈ rightQuotientLang L ⊤ ↔ ∃ v ∈ L, w <+: v := by
  rw [mem_rightQuotientLang]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨w ++ x, hx, List.prefix_append w x⟩
  · rintro ⟨_, hv, x, rfl⟩
    exact ⟨x, trivial, hv⟩

end Cslib.Language
