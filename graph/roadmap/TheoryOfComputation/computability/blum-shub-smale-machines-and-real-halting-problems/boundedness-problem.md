# The boundedness problem for analytic machines

Let $\langle\mathcal M\rangle$ be the code of an analytic machine and let $\vec x$ be a finite real input vector. The **boundedness problem** $\mathbb B$ consists of the pairs $(\langle\mathcal M\rangle,\vec x)$ for which the sequence of vectors printed by $\mathcal M$ on $\vec x$ is bounded. There must be a single bound on the $1$-norm $\lVert\vec y\rVert_1=\sum_i |y_i|$ of every vector printed in that run.

A finite output sequence, including the empty sequence, counts as bounded. It is the output that must be bounded, not the running time: a computation may run forever and eventually stop printing.

## Depends on

- [Analytic machines](analytic-machines.md)

## Proof depends on

None.

## Sources

- T. Gärtner and M. Ziegler, [*Real Analytic Machines and Degrees: A Topological View on Algebraic Limiting Computation*](https://arxiv.org/abs/1006.0398v3), *Logical Methods in Computer Science* 7(3:11), 2011, §3.1, p. 14 (definition before Proposition 3.2 and finite-output convention); §1.6, pp. 4–5 (norm and finite output).
