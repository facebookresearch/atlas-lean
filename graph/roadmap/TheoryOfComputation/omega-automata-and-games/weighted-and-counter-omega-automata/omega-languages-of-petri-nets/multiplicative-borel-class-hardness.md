# Hardness of the multiplicative Borel-class test for Petri net ω-languages

Let $(\mathcal P_z)_{z\in\mathbb N}$ be the source's Gödel numbering of nondeterministic real-time Büchi automata with four blind counters, over $\Gamma=\Sigma\cup\{A,B,0\}$, where $\Sigma$ is the fixed finite alphabet of the one-counter index problems (at least two letters) and the three extra symbols are fresh. Write $L(\mathcal P_z)$ for the infinite words with an accepting run.

For each fixed countable ordinal $\alpha\ge2$, the index set

$$
\{z\in\mathbb N:L(\mathcal P_z)\in \boldsymbol\Pi^0_\alpha(\Gamma^\omega)\}
$$

is $\Pi^1_2$-hard under total computable injective reductions. The class $\boldsymbol\Pi^0_\alpha$ is the boldface multiplicative class in the prefix topology; the input is the machine index $z$, not a code for $\alpha$.

## Proof idea

The proof uses the computable injection $z\mapsto g(z)$ from the one-counter model with a zero test. The translation preserves and reflects membership in $\boldsymbol\Pi^0_\alpha$, so the corresponding one-counter index set reduces to this one. This gives a lower bound, not a completeness assertion.

## Depends on

- [Real-time Büchi automata with blind counters](real-time-buchi-blind-counter-automata.md)
- [Analytical hierarchy and computable injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Borel classes of infinite words](borel-classes-of-infinite-words.md)

## Proof depends on

- [Borel index-set hardness for one-counter ω-languages](one-counter-borel-index-hardness.md)
- [Borel classes under the four-blind-counter translation](borel-transfer-under-blind-counter-coding.md)

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), Theorem 5.2(2) and its proof; Theorem 5.1(2) is the one-counter input.
