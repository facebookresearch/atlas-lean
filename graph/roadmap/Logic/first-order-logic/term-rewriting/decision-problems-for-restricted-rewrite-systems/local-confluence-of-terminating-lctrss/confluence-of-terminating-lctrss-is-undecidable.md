# Confluence of terminating LCTRSs is undecidable

Let $\Sigma$ be the many-sorted signature of [the LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md), and say that a finite [logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md) over $\Sigma$ has *linear constraints* if in every constraint of its rules each product $s \cdot t$ has an integer value as $s$ or as $t$. The page assumes that there are countably many variables $x^\iota_0, x^\iota_1, \ldots$ of each sort $\iota$, and that the finite LCTRSs over $\Sigma$ are coded by natural numbers $\ulcorner \mathcal R \urcorner$ through a coding computable in both directions: the code of a system is computable from the system, and from a number one can compute whether it codes a system and, if it does, the system. Then no multi-stack machine computes a total function $g : \mathbb N \to \mathbb N$ such that, for every finite LCTRS $\mathcal R$ over $\Sigma$ with linear constraints that is terminating,

$$
g(\ulcorner \mathcal R \urcorner) = 1 \iff \mathcal R \text{ is confluent}.
$$

Here terminating and confluent are meant as on [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md), confluence being that $t \leftarrow^* s \to^* u$ implies $t \to^* v \leftarrow^* u$ for some term $v$, and a function computed by a multi-stack machine is meant as on [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). The value of $g$ on codes of other systems is not constrained.

## Remarks

The source states: "We show that (local) confluence of terminating logically constrained rewrite systems is undecidable, even when the underlying theory is decidable." (Abstract, p. 298), "in Sect. 3 we show that (local) confluence of terminating LCTRSs is undecidable, even for a decidable fragment of the theory of integers." (p. 298), and "We also proved that (local) confluence of terminating LCTRSs over a decidable theory is undecidable in general." (Sect. 7, p. 313). Its Theorem 1 states the local form only (p. 301). The page states the result for the finite systems with linear constraints over the signature of the source's proof, and adds the variables, the coding and the reading of undecidability as the absence of a multi-stack machine.

## Depends on

- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Confluence of a relation](../../confluence-of-a-relation.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Local confluence of terminating LCTRSs is undecidable](local-confluence-of-terminating-lctrss-is-undecidable.md)
- [Newman's lemma](../../newman-s-lemma.md)

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Abstract and Section 1, p. 298; Section 3, Theorem 1, p. 301; Section 7, p. 313.
