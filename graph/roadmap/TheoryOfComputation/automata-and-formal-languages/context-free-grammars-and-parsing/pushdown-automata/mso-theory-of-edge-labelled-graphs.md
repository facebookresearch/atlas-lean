# Monadic second-order theory of an edge-labelled graph

Fix a finite alphabet $B$ and a directed graph $G=(V,E)$ with $E\subseteq V\times B\times V$.
The vertex set $V$ may be infinite. There is one binary relation $R_b$ for each $b\in B$:
$R_b(v,w)$ holds exactly when $(v,b,w)\in E$.

In monadic second-order logic (MSO) over this signature, individual variables $x,y$ range over
vertices and set variables $X$ range over **all** subsets of $V$, not just finite ones. The atoms are
$x=y$, $R_b(x,y)$ and $x\in X$. Formulas are built from them by negation, conjunction, disjunction
and existential or universal quantification of either kind of variable. In particular, set quantifiers
are over sets of vertices, not sets of edges. If the only free variable of a formula $\varphi(x)$
is a vertex variable $x$, then $G\models\varphi(v)$ means the formula holds with $x$ assigned the
vertex $v$.

A sentence has no free variable of either kind. The MSO theory of $G$ is the set of sentences true
in $G$. This theory is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
if an algorithm, given any MSO sentence over the signature, halts and answers yes exactly when
that sentence is true in $G$. The graph is fixed; the sentence is the input.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [*Marking Shortest Paths On Pushdown Graphs Does Not Preserve MSO Decidability*](https://arxiv.org/pdf/1510.04000v2), *Information Processing Letters* 116(10), 638–643 (2016), arXiv:1510.04000v2, §2, p. 3 (labelled graphs), and §2.2, p. 6 (syntax, interpretation and decidability).
