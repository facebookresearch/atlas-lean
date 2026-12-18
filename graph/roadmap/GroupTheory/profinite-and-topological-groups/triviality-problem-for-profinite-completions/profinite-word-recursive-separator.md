# Recognizing profinitely trivial words yields a recursive separator

Fix a finite group presentation $G=\langle A\mid R\rangle$ and disjoint sets $S_0,S_1\subseteq\mathbb N=\{0,1,2,\ldots\}$. Suppose an algorithm returns two words $u_k,v_k$ for every $k\in\mathbb N$, each encoded as a finite string of generators from a fixed numbering of $A$ and their formal inverses. All images below are taken under the natural map to $\widehat G$. Suppose both words have identity image for $k\in S_1$, and at least one has nonidentity image for $k\in S_0$. If the set of words with identity image is recursively enumerable, then

$$
D=\{k\in\mathbb N : u_k\text{ and }v_k\text{ both have identity image in }\widehat G\}
$$

has decidable membership, contains $S_1$, and is disjoint from $S_0$.

## Depends on

- [Group](../../group-basics/group.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Profinite completion](../profinite-rigidity/profinite-completion.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Recognizing words with nonidentity image in a finite quotient](finite-quotient-word-recognizability.md)

## Sources

- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", Inventiones Mathematicae 202 (2015), 839–874, doi:10.1007/s00222-015-0578-8; arXiv:1401.2273v3, Section 2, recursive-separator argument in the proof of Theorem 2.1, p. 6.
