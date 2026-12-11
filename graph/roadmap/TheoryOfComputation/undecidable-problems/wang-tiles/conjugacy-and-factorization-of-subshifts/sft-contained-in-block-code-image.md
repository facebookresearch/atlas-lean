# Containment of an SFT in a block-code image is Π⁰₂

Fix $d\ge 2$. Let $X$ and $Y$ be subshifts of finite type on $\mathbb Z^d$, given by finite forbidden-pattern presentations. Let $F$ apply a given finite-window local rule at every lattice site, with input alphabet that of $X$ and output alphabet that of $Y$. Deciding whether $Y\subseteq F(X)$ is in $\Pi^0_2$.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [Block codes and their local rules](../../../equivalence-of-models/cellular-automata/group-foundations/cellular-automata-on-groups.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Extensibility of a pattern from admissible blocks](extensibility-by-admissible-blocks.md)
- [Finite topological spaces are compact](../../../../Topology/compactness/finite-topological-space-compact.md)
- [Tychonoff’s theorem](../../../../Topology/compactness/tychonoff-theorem.md)

## Proof idea

For every extensible pattern of $Y$, the proof asks for an admissible pattern of $X$ mapping to it. Taking larger and larger patterns of a point of $Y$ gives a preimage by compactness.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, §3.1, Lemma 12 and its proof, p. 495.
