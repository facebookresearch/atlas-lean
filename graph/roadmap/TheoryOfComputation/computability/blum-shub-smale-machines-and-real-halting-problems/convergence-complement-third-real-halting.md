# The convergence complement and the third real halting problem

Let $\mathbb K$ be the [convergence problem for analytic machines](analytic-machine-convergence.md): membership requires a convergent infinite output, and finite output is treated as divergent. Let $\mathbb H$ be the BSS halting problem. Then

$$
\mathbb K^{\mathrm c}\preceq\mathbb H^{\mathbb H^{\mathbb H}}
\qquad\text{and}\qquad
\mathbb H^{\mathbb H^{\mathbb H}}\preceq\mathbb K^{\mathrm c}.
$$

Here $\preceq$ is BSS many-one reducibility by total BSS-computable maps.
The third real halting problem is halting for a constant-free oracle BSS
program with oracle $\mathbb H^{\mathbb H}$, the halting problem for
constant-free oracle BSS programs with oracle $\mathbb H$. It is the
*complement* of $\mathbb K$ that has this many-one degree, not $\mathbb K$.

## Depends on

- [The convergence problem for analytic machines](analytic-machine-convergence.md)
- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

- [A natural-quantifier normal form for the third real halting problem](third-real-halting-normal-form.md)
- [A natural-quantifier test for divergence of analytic output](analytic-output-divergence-normal-form.md)
- [A dyadic-output construction for a natural-quantifier predicate](dyadic-search-analytic-output.md)

## Sources

- T. Gärtner and M. Ziegler, “Real analytic machines and degrees: a topological view on algebraic limiting computation”, *Logical Methods in Computer Science* 7(3):11 (2011), [arXiv:1006.0398v3](https://arxiv.org/abs/1006.0398v3): §3.3, Definition 3.10 and Theorem 3.11(c,d), pp. 17–18.
