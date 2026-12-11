# MSO theory of an edge-labelled graph

Fix a finite alphabet $A$ and a directed graph $G=(V,E)$ with $E\subseteq V\times A\times V$. There is a binary relation $E_a$ for each $a\in A$: $E_a(x,y)$ means $(x,a,y)\in E$. In monadic second-order logic (MSO) the individual variables range over vertices, and the set variables range over **all** subsets of $V$. The atoms are $x=y$, $E_a(x,y)$ and $x\in X$. Formulas are built with Boolean connectives and quantification over variables of either sort. There are no edge-set variables.

The MSO theory of $G$ is the set of sentences (formulas with no free variables) true in $G$. It is decidable if an algorithm, given any such sentence, halts and decides whether it is true in this fixed graph. The decision problem is not satisfiability over a class of graphs.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §2, p. 3 (labelled graph), and §2.2, p. 6 (syntax, semantics and decision problem).
