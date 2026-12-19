# The convergence problem for analytic machines

Let $\mathbb R^*$ be the set of finite real vectors. The convergence problem
$\mathbb K$ is the set of pairs $(\langle \mathcal M\rangle,\vec x)$ for which
the analytic machine $\mathcal M$ on input $\vec x\in\mathbb R^*$ prints an
infinite sequence of vectors $(\vec y_n)_{n\ge1}$ with a limit. The program code
$\langle\mathcal M\rangle$ is finite and constant-free, as for the BSS halting
problem; any other real constants the program needs are given as input data.

Having a limit means there is a dimension $d$ such that all but finitely many
$\vec y_n$ lie in $\mathbb R^d$, and that this tail converges in the usual
$1$-norm of $\mathbb R^d$. No convergence rate is required. A machine that
prints only finitely many vectors is not in $\mathbb K$ on that input,
whether it halts or keeps running without printing again.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)
- [Analytic machines](analytic-machines.md)

## Sources

- T. Gärtner and M. Ziegler, “Real analytic machines and degrees: a topological view on algebraic limiting computation”, *Logical Methods in Computer Science* 7(3):11 (2011), [arXiv:1006.0398v3](https://arxiv.org/abs/1006.0398v3): §1.6, Eq. (1.4), Remark 1.4, Example 1.5(a) for the constant-free coding convention, and §3.3, Definition 3.10, p. 17.
