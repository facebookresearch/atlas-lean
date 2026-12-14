# A variant of the Post correspondence problem with fixed pairs is undecidable

There are a fixed alphabet and a fixed list of pairs of words for which it is undecidable whether a given prefix word can be completed to a match.

The *variant Post correspondence problem* asks, given an alphabet $\Gamma$, pairs $(u_1, v_1), \ldots, (u_n, v_n)$ of words over $\Gamma$ and a word $w \in \Gamma^*$, whether there is a sequence $i_1, \ldots, i_\ell$ over $\{1, \ldots, n\}$ with $w\, u_{i_1} \cdots u_{i_\ell} = v_{i_1} \cdots v_{i_\ell}$.

**Lemma (Karandikar and Schnoebelen).** There are a fixed alphabet $\Gamma$ and a fixed sequence of pairs over $\Gamma$ for which the variant Post correspondence problem, with only $w$ as input, is undecidable.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source sketches the proof: "One adapts the standard undecidability proof for PCP. Instead of reducing from the question whether a given TM halts, one reduces from the question whether a fixed TM accepts a given input", taking a universal machine, so that the machine fixes the pairs and its input gives $w$. A good expansion links a page for the undecidability of acceptance by a fixed universal machine and a page for the adapted reduction.

## Sources

- P. Karandikar and P. Schnoebelen, "Decidability in the logic of subsequences and supersequences", in *35th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2015)*, Leibniz International Proceedings in Informatics 45, Schloss Dagstuhl, 2015, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; read as arXiv:1510.03994v1, <https://arxiv.org/abs/1510.03994v1>: Section 4.3, Definition 4.4 and Lemma 4.5 with its proof sketch.
