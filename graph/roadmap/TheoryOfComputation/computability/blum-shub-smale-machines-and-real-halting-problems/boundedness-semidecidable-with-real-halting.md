# Real halting semidecides boundedness of analytic-machine output

Let $\mathbb B$ be the boundedness problem for analytic machines and $\mathbb H$ the real halting problem. There is a Blum–Shub–Smale machine with oracle $\mathbb H$ that halts on exactly the pairs $(\langle\mathcal M\rangle,\vec x)$ for which the output of $\mathcal M$ on $\vec x$ is bounded. It halts if $\mathcal M$ prints only finitely many vectors, and runs forever if the printed vectors have unbounded norms.

## Proof idea

Gärtner and Ziegler try the bounds $n=1,2,\ldots$ in order. For each $n$, ask $\mathbb H$ whether the simulation that waits for $\mathcal M$ to print a vector of norm greater than $n$ ever halts. If it does, try the next bound. If it does not, accept: every vector printed in the run has norm at most $n$.

## Depends on

- [The boundedness problem for analytic machines](boundedness-problem.md)
- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

None.

## Sources

- T. Gärtner and M. Ziegler, [*Real Analytic Machines and Degrees: A Topological View on Algebraic Limiting Computation*](https://arxiv.org/abs/1006.0398v3), *Logical Methods in Computer Science* 7(3:11), 2011, §3.1, Proposition 3.2(a), p. 14.
