# Boundedness has the BSS many-one degree of iterated real halting

The boundedness problem $\mathbb B$ for analytic machines and the iterated real halting problem $\mathbb H^{\mathbb H}$ are BSS many-one equivalent:

$$
\mathbb B\preceq\mathbb H^{\mathbb H}
\qquad\text{and}\qquad
\mathbb H^{\mathbb H}\preceq\mathbb B.
$$

Here $\mathbb H^{\mathbb H}$ asks whether a Blum–Shub–Smale machine with the real halting oracle $\mathbb H$ halts on its input. In each direction $\preceq$ denotes a total BSS-computable many-one reduction, not a reduction with an oracle.

## Depends on

- [The boundedness problem for analytic machines](boundedness-problem.md)
- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

- [Real halting semidecides boundedness of analytic-machine output](boundedness-semidecidable-with-real-halting.md)
- [Cucker’s characterization of semidecidability relative to real halting](cucker-real-halting-normal-form.md)
- [Real halting does not decide boundedness of analytic-machine output](boundedness-undecidable-with-real-halting.md)

## Sources

- T. Gärtner and M. Ziegler, [*Real Analytic Machines and Degrees: A Topological View on Algebraic Limiting Computation*](https://arxiv.org/abs/1006.0398v3), *Logical Methods in Computer Science* 7(3:11), 2011, p. 14 (comparison immediately before §3.1 and Proposition 3.2), p. 15 (paragraph following Definition 3.3), and p. 4 (Fact 1.3).
