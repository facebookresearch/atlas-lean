# Upward Löwenheim–Skolem theorem

Let $M$ be an infinite structure for a first-order language $L$. Let $\kappa$ be a cardinal at least as large as both the set of symbols of $L$ and the carrier of $M$. There are an $L$-structure $N$ of cardinality **exactly** $\kappa$ and an elementary embedding $e:M\to N$.

Elementarity concerns the specified map and **all formulas with parameters**: for every $L$-formula $\varphi$ and tuple $\bar a$ of the appropriate length in $M$,

$$
M\models\varphi[\bar a]\quad\Longleftrightarrow\quad
N\models\varphi[e(\bar a)].
$$

Thus one can identify $M$ with its image in $N$; literal inclusion of carriers is not an assumption. Agreement on closed sentences alone would not say that a given embedding is elementary. The cardinal bounds are non-strict. If $\kappa=|M|$ and the language bound holds, one can use an isomorphic copy of $M$ in the target universe (the identity in the same universe). A proper extension is not required. Mathlib uses cardinal lifts to express the two comparisons across universes.

The formal proof names the elements of $M$ in its elementary diagram, first gets a sufficiently large model of that diagram, then takes an elementary substructure of cardinality $\kappa$ in the expanded language and its reduct to $L$. This use of the diagram keeps the embedding of the *given* model, rather than merely producing some model of the same sentences.

## Sources

- [Mathlib: `FirstOrder.Language.exists_elementaryEmbedding_card_eq_of_ge`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Satisfiability.lean#L215-L234), the elementary-embedding conclusion and proof. See [the symbol cardinal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Basic.lean#L90-L96) and [the formula-preservation condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/ElementaryMaps.lean#L42-L54).
- U. Waldmann, [*Automated Reasoning I*, winter 2019/20](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), §3.12, remark after Theorem 3.38, p. 80. In the equality-free setting with a constant symbol fixed in §3.7, p. 61, the remark discusses cardinalities of **models of a theory**. It does not specify an elementary embedding of a prescribed model. The stronger conclusion above is the one stated by Mathlib.
