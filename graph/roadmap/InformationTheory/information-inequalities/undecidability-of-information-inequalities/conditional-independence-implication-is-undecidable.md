# Conditional independence implication is undecidable

No algorithm decides whether a finite list of conditional independence statements among random variables with finite support implies another such statement; this answers a question open since the semi-graphoid axioms of Pearl and Paz were shown incomplete.

For random variables $X_1, \dots, X_k$ and $\mathcal{U} \subseteq \{1, \dots, k\}$ write $X_{\mathcal{U}}$ for the tuple $(X_u)_{u \in \mathcal{U}}$, and $X_{\mathcal{U}} \perp X_{\mathcal{V}} \mid X_{\mathcal{W}}$ for [conditional independence](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md) of $X_{\mathcal{U}}$ and $X_{\mathcal{V}}$ given $X_{\mathcal{W}}$.

**Theorem (Li).** The following problem is undecidable: given $k, l \in \mathbb{Z}_{>0}$ and sets $\mathcal{U}_i, \mathcal{V}_i, \mathcal{W}_i \subseteq \{1, \dots, k\}$ for $i = 0, \dots, l$, pairwise disjoint for each $i$, decide whether the implication

$$
\bigwedge_{i=1}^{l} \bigl( X_{\mathcal{U}_i} \perp X_{\mathcal{V}_i} \mid X_{\mathcal{W}_i} \bigr) \ \Longrightarrow\ X_{\mathcal{U}_0} \perp X_{\mathcal{V}_0} \mid X_{\mathcal{W}_0}
$$

holds for all jointly distributed random variables $X_1, \dots, X_k$ with finite support (Theorem 3 of the source).

The theorem also holds for discrete random variables with finite or countably infinite support. If all the variables have bounded cardinality the implication problem is decidable (Geiger and Meek; Niepert), and earlier work of the same author showed undecidability when only some variables have bounded cardinality.

## Depends on

- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Word consequences over finite monoids are undecidable](../../../ComputerScience/databases/dependencies-and-the-chase/implication-proofs/finite-monoid-word-consequences-undecidable.md)
- [The Fano–non-Fano condition](fano-non-fano-condition.md)
- [The conditional independence predicate for an endomorphism](endomorphism-encoding-predicate.md)
- [An encoded variable determines a unique endomorphism](encoded-endomorphism-is-unique.md)

## Expansion

Li adapts the strategy of Herrmann’s proof for embedded multivalued dependencies, starting from the uniform word problem for finite monoids. The [Fano–non-Fano condition](fano-non-fano-condition.md) gives the constraints of Section II. The [endomorphism predicate](endomorphism-encoding-predicate.md) and [uniqueness theorem](encoded-endomorphism-is-unique.md) specify how to read an endomorphism from a variable once a group labeling is fixed. The full reduction also uses the following steps:

- Construct an abelian group labeling from every Fano–non-Fano family and realize every finite abelian group by such a family (Propositions 6 and 12). The support-size and uniformity facts for the triple predicate are invoked in these constructions and in the endomorphism encoding; the triple predicate page defines the condition but does not state these consequences.
- Realize each endomorphism of the labeled group by a variable satisfying the encoding predicate (Proposition 15), then express composition and equality of represented endomorphisms by conditional independence constraints (Propositions 16–20).
- Put the uniform word problem in product-equation form, embed each finite monoid in the endomorphism monoid of a finite abelian group, and use the embedding to transfer validity in both directions between finite monoids and these endomorphism monoids (Section III.A, equations (11)–(12) and Proposition 13). Li refers to Herrmann’s Proposition 19 for the embedding proof.
- Prove that the random-variable implication is valid exactly when the corresponding product-equation implication holds in all such endomorphism monoids (Proposition 21). Turn the auxiliary witnesses in the antecedent into universally quantified variables of the implication, and use Li’s earlier disjointness reduction (reference [81], Theorem 4) to remove repeated indices within a conditional independence statement. The countable-support extension uses the finiteness consequence of the triple condition noted in the footnote to Theorem 3.
- Invoke Gurevich’s undecidability theorem for the uniform word problem for finite monoids (reference [79]).

## Sources

- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication", IEEE Transactions on Information Theory 69 (2023), no. 6, 3493–3510, https://doi.org/10.1109/TIT.2023.3247570; read in arXiv:2205.11461v3 (Theorem 3, its footnote, the introduction and Sections II and III of arXiv:2205.11461v3).
