# The elementary theory of Young's lattice is undecidable

The first-order theory of Young's lattice, as an ordered set, is undecidable; with the constant [1]+[1] added, already its Σ₄ part is undecidable.

Let $\mathcal P$ be the set of all integer partitions, including the empty partition, ordered by containment of their Young diagrams as on the page for [Young's lattice](young-s-lattice.md); this is Wires's notation (Section 2 of the source).

**Theorem (Wires).** The elementary (first-order) theory of [Young's lattice](young-s-lattice.md) $\mathbf Y = \langle \mathcal P, \le \rangle$ in the language of the order relation is undecidable (Theorem 3.16 of the source).

The source proceeds by a sharper claim: with $\mathbf Y^\ast = \langle \mathcal P, \le, [1] + [1] \rangle$, Young's lattice with a constant for the partition $(1, 1)$, the set of $\Sigma_4$ sentences true in $\mathbf Y^\ast$ is stated to be undecidable (Theorem 3.15, [its own page](sigma4-theory-of-young-s-lattice-with-a-constant-is-undecidable.md)). That page records the gaps in the proof of the syntactic bound.

Theorem 3.16 also states that this theory is "inherently non-finitely axiomatizable", a property the source derives from results of Tarski, Mostowski and Robinson on interpretations of arithmetic without defining it; that clause is left out of the statement above. Here a $\Sigma_n$ sentence is one equivalent to a prenex sentence with $n$ alternating blocks of quantifiers beginning with an existential block. The constant is needed to break the symmetry of conjugation, since $[2]^\partial = [1] + [1]$. The same paper shows that $\mathbf Y^\ast$ has the maximal definability property: its definable relations are exactly the arithmetically definable ones under a suitable coding of partitions by natural numbers (Theorem 4.4). It conjectures that the $\Sigma_1$ theory of $\mathbf Y$ is NP-complete (Conjecture 5.1) and that the $\Sigma_1$ theory with constants for all partitions is undecidable (Conjecture 5.3).

## Depends on

- [Young's lattice](young-s-lattice.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [The Σ₄ theory of Young's lattice with a constant is undecidable](sigma4-theory-of-young-s-lattice-with-a-constant-is-undecidable.md)

## Proof depends on

None.

## Expansion

The pure-order transfer itself is elementary. In the order language one can define the unique bottom, its unique one-box cover, and the set of two covers of that element: the two-box row and two-box column. Replace the named column in an expanded-language sentence by a variable and existentially quantify it over those two covers. The two resulting pointed structures are isomorphic by diagram conjugation, so the translation preserves truth in the expanded structure. Consequently undecidability of the expanded theory implies undecidability of the pure order theory. This transfer does not assert the same quantifier-fragment bound for the pure order.

A good expansion settles the expanded-theory undecidability prerequisite or gives an independent proof in pure order. The separate inherent non-finite-axiomatizability claim is not part of this node's theorem; Wires cites Tarski, Mostowski and Robinson for interpretation-theoretic conclusions.

## Sources

- Alexander Wires, "Complexity in Young's lattice", *Annals of Pure and Applied Logic* 173(4), 2022, article 103075, doi:[10.1016/j.apal.2021.103075](https://doi.org/10.1016/j.apal.2021.103075); read as arXiv:1907.13360v1, <https://arxiv.org/abs/1907.13360v1>, whose numbering is used: Section 2 (prenex classes $\Sigma_n$), Theorem 3.15 and Theorem 3.16 in Section 3 ("Arithmetic"), Theorem 4.4 in Section 4, and Conjectures 5.1 and 5.3 in Section 5.
