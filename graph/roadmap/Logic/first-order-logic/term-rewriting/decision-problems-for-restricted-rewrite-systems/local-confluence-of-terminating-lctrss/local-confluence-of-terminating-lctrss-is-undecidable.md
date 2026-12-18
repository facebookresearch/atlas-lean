# Local confluence of terminating LCTRSs is undecidable

Let $\Sigma$ be the many-sorted signature of [the LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md): the theory sorts $\mathsf{Int}$ and $\mathsf{Bool}$ with the theory symbols $>$, $+$, $\cdot$, $=$ and $\wedge$ and the integer and truth values, and the further sorts $\mathsf{PCP}$ and $\mathsf{String}$ with the term symbols $\mathsf e$, $\mathsf 0$, $\mathsf 1$, $\mathsf{start}$, $\top$, $\bot$, $\mathsf{test}$, $\mathsf{alpha}$ and $\mathsf{beta}$. Say that a finite [logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md) over $\Sigma$ has *linear constraints* if in every constraint of its rules each product $s \cdot t$ has an integer value as $s$ or as $t$.

The page assumes that there are countably many variables $x^\iota_0, x^\iota_1, \ldots$ of each sort $\iota$, and that the finite LCTRSs over $\Sigma$ are coded by natural numbers $\ulcorner \mathcal R \urcorner$ through a coding computable in both directions: the code of a system is computable from the system, and from a number one can compute whether it codes a system and, if it does, the system. Then no multi-stack machine computes a total function $g : \mathbb N \to \mathbb N$ such that, for every finite LCTRS $\mathcal R$ over $\Sigma$ with linear constraints that is terminating,

$$
g(\ulcorner \mathcal R \urcorner) = 1 \iff \mathcal R \text{ is locally confluent}.
$$

Here terminating and locally confluent are meant as on [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md), and a function computed by a multi-stack machine is meant as on [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md). The value of $g$ on codes of other systems is not constrained.

## Remarks

The source states the result as its Theorem 1, for terminating LCTRSs (p. 301), and announces in its introduction that it holds even for a decidable fragment of integer arithmetic (p. 298). Its proof reduces the Post correspondence problem, citing Post's 1946 paper as its reference [16] (pp. 301 and 316), under the standing assumption that $\alpha_i \neq \beta_i$ for some $i \in \{1, \ldots, N\}$ (p. 301). It notes that $N$ and $i$ stand for values in the constraints of its systems, while $n$ and $m$ are variables there (p. 302).

The source's claims beyond the statement above. The assumption on $P$ loses no generality, because every instance that violates it is solvable for trivial reasons (p. 301). All constraints of the systems therefore lie in linear integer arithmetic, whose validity is decidable, and $\to_{\mathcal R_P}$ is a computable relation (p. 302).

The source states Theorem 1 for terminating LCTRSs without fixing a signature or a coding; the page states it for the finite systems with linear constraints over the signature of the source's proof, and adds the variables, the coding and the reading of undecidability as the absence of a multi-stack machine.

## Depends on

- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Confluence of a relation](../../confluence-of-a-relation.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The LCTRS of a binary Post correspondence instance is terminating](termination-of-the-lctrs-of-a-binary-pcp-instance.md)
- [The LCTRS of a binary Post correspondence instance is locally confluent if and only if the instance has no solution](local-confluence-of-the-lctrs-of-a-binary-pcp-instance.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source reduces from the Post correspondence problem for instances $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ with $\alpha_i, \beta_i \in \{0, 1\}^+$, which it cites from Post's paper. A good expansion adds, or links, a page stating that this problem is undecidable: that no multi-stack machine decides, for finite lists of dominoes over $\{0, 1\}$ with [nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md), whether they have a [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md). Post poses the problem for an arbitrary finite set of pairs $(g_1, g_1'), \ldots, (g_\mu, g_\mu')$ of nonempty strings over the letters $a$ and $b$, and announces a proof that no recursive procedure solves the correspondence decision problem in its general form (p. 264). [The Post correspondence problem is undecidable over the binary alphabet](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md) states the problem for dominoes whose words may be empty, which does not give the restriction to nonempty words; [MPCP is undecidable](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-mpcp.md) is stated for instances with nonempty words, and [PCP over a finite alphabet many-one reduces to PCP over the binary alphabet](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/many-one-reducible-pcp-bool.md) gives the step to two letters; a route through them also needs the reductions from MPCP to PCP and to two letters to send instances with nonempty words to instances with nonempty words.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 1, p. 298; Section 3, Theorem 1 and its proof, pp. 301–302; the references, p. 316.
- E. L. Post, "A variant of a recursively unsolvable problem", *Bulletin of the American Mathematical Society* 52(4), 1946, pp. 264–268, [doi:10.1090/S0002-9904-1946-08555-9](https://doi.org/10.1090/S0002-9904-1946-08555-9); read in the scan of the journal pages served by [Project Euclid](https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society/volume-52/issue-4/A-variant-of-a-recursively-unsolvable-problem/bams/1183507843.full), whose page numbers are used: the correspondence decision problem and the theorem, p. 264, cited in `## Expansion` only.
