# Inclusion of terminal-free non-erasing pattern languages over two letters is undecidable

Fix an alphabet $\Sigma$ of exactly two letters and a countably infinite set $X$ of variables disjoint from $\Sigma$.
A terminal-free pattern $p$ is a nonempty word over $X$. Its language $L_{NE}(p)$ consists of the words obtained by
replacing each variable by a nonempty word over $\Sigma$, using the same word at every occurrence of that variable.
There are no regular or length constraints.

**Theorem (Saarela).** No algorithm decides, given two such patterns $p$ and $q$, whether
$L_{NE}(p) \subseteq L_{NE}(q)$.

## Depends on

- [Pattern](pattern.md)
- [Non-erasing pattern language](non-erasing-language.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Dependencies not recorded.

## Expansion

Identify and link the starting undecidability result and the reduction in Saarela's proof. In particular, account for how the reduction works with just two letters in the substitution alphabet and no letters in either pattern.

## Sources

- D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern languages with length constraints is undecidable", CPM 2025, LIPIcs 331, paper 4, doi:10.4230/LIPIcs.CPM.2025.4, arXiv:2411.06904v2, §§1 and 2.1 and §3, Theorem 10, attributed there to A. Saarela.
