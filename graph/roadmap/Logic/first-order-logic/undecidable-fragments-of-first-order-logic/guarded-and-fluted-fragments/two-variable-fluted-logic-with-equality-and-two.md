# Two-variable fluted logic with equality and two transitive relations is undecidable

Satisfiability and finite satisfiability of two-variable fluted sentences with equality and two binary predicates interpreted as transitive relations are both undecidable.

**Theorem (Pratt-Hartmann and Tendera).** The problems $\mathrm{Sat}(\mathcal{FL}^2_=\,2\mathrm T)$ and $\mathrm{FinSat}(\mathcal{FL}^2_=\,2\mathrm T)$ are undecidable. That is, there is no algorithm that decides, for a sentence of the two-variable [fluted fragment](fluted-fragment.md) over a relational signature with ordinary predicates of arity at most $2$, with the equality atom $x_1 = x_2$ and with two distinguished binary predicates $T_1, T_2$, whether it has a model in which $T_1$ and $T_2$ are transitive; and none that decides whether it has such a finite model. Both are Theorem 25 of the source, proved from the recursive inseparability of the tiling systems that have a periodic tiling of $\mathbb N^2$ from those that have no tiling of $\mathbb N^2$ (Proposition 23 there).

Both problems remain undecidable for sentences that also lie in the guarded fragment, and when one of the two transitive relations is required to be an equivalence relation, giving $\mathcal{FL}^2_=\,1\mathrm T1\mathrm E$ (Corollary 26 of the source). With only one transitive relation, $\mathcal{FL}^m_=\,1\mathrm T$ is decidable for all $m$ (Theorem 20 of the source); decidability of $\mathcal{FL}^m\,2\mathrm T$ without equality is left open there.

## Depends on


- [Fluted fragment](fluted-fragment.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Guarded fragment of first-order logic](guarded-fragment.md)

## Proof depends on


- [Grid tiling system](grid-tiling-system.md)
- [Tiling of the natural-number grid](natural-number-grid-tiling.md)
- [Periodic tiling of the natural-number grid](periodic-natural-number-grid-tiling.md)
- [Grid tilings from square completion](grid-tilings-from-square-completion.md)

## Expansion

The reduction still needs a soundness theorem for a corrected encoding: every model must contain a nonempty set of tile-labelled points with legal adjacencies, successors in both directions and a completing square for every pair of horizontal and vertical moves from the same point, all within that set.

The grid step requires a sound two-variable fluted sentence $\varphi_{\mathrm{grid}}$ with equality interpreted as identity and $T_1,T_2$ interpreted as transitive relations. In the construction of Section 4.1, local successor existence and square completion (Lemma 24, equations (33)–(34)) are used to obtain a map from $\mathbb N^2$ into each model that preserves horizontal and vertical successors. The map need not be injective.

The tile step forms $\eta_{\mathcal C}$ by adjoining a distinct unary predicate for each tile type, requiring exactly one tile label per element, and imposing the horizontal and vertical adjacency constraints on successor pairs (equations (35)–(36)). Given a successor-preserving grid map, pulling back the tile labels yields a tiling of $\mathbb N^2$. The converse requires expanding the intended grid to a model from an arbitrary tiling. The finite-model equivalence requires a finite model construction from a periodic tiling and a proof that a finite model yields a periodic tiling, not merely a tiling.

The clauses printed in arXiv:2006.11169v1 do not support the model constructions. Starting at address $(0,0)$, four consecutive vertical steps use $T_1,T_2,T_1,T_2$. Equation (31) adds $T_1$ to the second step, and (29) adds $T_2$ to the composite $T_1$ edge of the first three steps. Transitivity of $T_2$ and (26) then identify the endpoint with the starting element. On row $j=1$, the same collapse holds for four horizontal steps from $(0,1)$, with (30) adding $T_1$ to the second step and (31) adding $T_2$ to the composite edge. In particular, the five-tile system requiring horizontal equality and vertical increment modulo $5$ has a periodic tiling but no model of the printed tile encoding. Both the intended grid model and the finite toroidal construction therefore require a corrected encoding.

The separation step uses the Gurevich–Koryakov result cited as Proposition 23: no decidable class of tiling systems contains every periodically tileable system and excludes every system with no tiling of $\mathbb N^2$. Section 4 states this result without proving it. A sound effective encoding must send periodically tileable systems to finitely satisfiable sentences and untileable systems to unsatisfiable sentences. Under those conditions, the preimage of the yes-instances of either $\mathrm{Sat}$ or $\mathrm{FinSat}$ would be a forbidden separator.

## Sources

- I. Pratt-Hartmann and L. Tendera, "The fluted fragment with transitive relations", *Annals of Pure and Applied Logic* 173(1), 2022, article 103042, <https://doi.org/10.1016/j.apal.2021.103042>; numbers from arXiv:2006.11169v1, <https://arxiv.org/abs/2006.11169v1>: Section 4.1: Lemma 24, Proposition 23, Theorem 25 and Corollary 26; Theorem 20.
- Y. Gurevich and I. O. Koryakov, "Remarks on Berger's paper on the domino problem", *Siberian Mathematical Journal* 13(2):319–321, 1972, <https://doi.org/10.1007/BF00971620>: the recursive inseparability used in the proof; not read directly here: this clause rests on its statement in the arXiv copy of the first source above (Proposition 23).
