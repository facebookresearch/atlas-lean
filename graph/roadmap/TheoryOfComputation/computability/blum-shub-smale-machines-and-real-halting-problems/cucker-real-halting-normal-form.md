# Cucker’s characterization of semidecidability relative to real halting

Let $\mathbb R^*$ be the set of finite real vectors, $\mathbb H$ the real halting problem for constant-free Blum–Shub–Smale (BSS) machines, and $\mathbb H^{\mathbb H}$ the halting problem for oracle BSS machines with oracle $\mathbb H$.

For every $S\subseteq\mathbb R^*$, the following are equivalent:

1. A BSS machine with oracle $\mathbb H$ semidecides $S$.
2. There is a BSS-decidable set $W\subseteq\mathbb R^*$ such that

    $$
    S=\{\vec x\in\mathbb R^*: \exists y\in\mathbb N\;\forall z\in\mathbb N,\ (\vec x,y,z)\in W\}.
    $$

3. $S$ is BSS many-one reducible to $\mathbb H^{\mathbb H}$.

The quantified witnesses in the second condition are natural numbers, not arbitrary real numbers; $W$ is decidable without an oracle.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

None.

## Sources

- T. Gärtner and M. Ziegler, [*Real Analytic Machines and Degrees: A Topological View on Algebraic Limiting Computation*](https://arxiv.org/abs/1006.0398v3), *Logical Methods in Computer Science* 7(3:11), 2011, §1.5, Fact 1.3(a)–(c) and equation (1.3), p. 4, attributed there to F. Cucker, “The Arithmetical Hierarchy over the Reals,” *Journal of Logic and Computation* 2(3), 1992, Theorems 2.11 and 2.13.
