# Elementary equivalence and agreement on sentences

Let $L$ be a first-order language with equality, and let $M$ and $N$ be $L$-structures. Their domains need not coincide or be nonempty. An $L$-sentence is a formula of $L$ with no free variables. Write $M\models\varphi$ when the sentence $\varphi$ is true in $M$.

Write $M\equiv_L N$ for elementary equivalence, meaning that the two complete theories are equal ([Complete theory of a first-order structure](theory-of-structure.md)). Then

$$
M\equiv_L N\quad\Longleftrightarrow\quad
\text{for every }L\text{-sentence }\varphi,\quad (M\models\varphi\ \Longleftrightarrow\ N\models\varphi).
$$

## Sources

- Mathlib, [`FirstOrder.Language.elementarilyEquivalent_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L723-L724 "FirstOrder.Language.elementarilyEquivalent_iff"), with [complete theory and elementary equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L703-L711 "FirstOrder.Language.ElementarilyEquivalent") and [truth of a sentence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L626-L628 "FirstOrder.Language.Sentence.Realize").
