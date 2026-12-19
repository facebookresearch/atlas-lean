# Induced blockings and existence of blocking solutions for arbitrarily large K

Let $D \subseteq \mathbb{F}_n$ be a finite nonempty set of column vectors with $\mathrm{supp}(D) = \{1, \dots, n\}$, using the [additive vector, blocking, and $\mathfrak{b}$-solution definitions](star-conditions-and-blockings.md).

1. **Large bases induce blockings (Lemma 8.7).** Suppose $K > \Delta D + 1$ is an integer, $\sigma \in \mathbb{F}_n^\top$ is nontrivial on $D$ (meaning $\sigma D \neq \{0\}$), and there exists $C \in \mathbb{N}$ such that $C + \sigma d \in K^{\mathbb{N}}$ for every $d \in D$. Then $\sigma$ induces a blocking on $D$.
2. **First-row replacement (Lemma 8.8).** If a $1$-variable substitution $\sigma \in \mathbb{F}_n^\top$ induces a blocking $\mathfrak{b}$ on $D$, then $\sigma$ is a $(\mathfrak{b}, 1)$-solution for $D$. In particular, for any $\mathfrak{b}$-solution $\boldsymbol{\sigma}$ for $D$, replacing the first row of $\boldsymbol{\sigma}$ by $\sigma$ again yields a $\mathfrak{b}$-solution for $D$.
3. **Existence of $\mathfrak{b}$-solutions (Lemma 8.13).** Let $\mathfrak{b}$ be a blocking of $D$. If there are infinitely many integers $K > 1$ for which there exist a $1$-variable substitution $\sigma \in \mathbb{F}_n^\top$ inducing $\mathfrak{b}$ on $D$ and an integer $C \in \mathbb{N}$ with $C + \sigma D \subseteq K^{\mathbb{N}}$, then $D$ has a $\mathfrak{b}$-solution.

## Depends on

- [Exponential power conditions, matrix blockings, and blocking solutions](star-conditions-and-blockings.md)

## Proof depends on

- [Selfdual theorem of the alternative and coordinate bounds on orthogonal nonnegative vectors](selfdual-alternative-and-coordinate-bound.md)

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 8.4 (Lemmas 8.7 and 8.8) and Section 8.5 (Lemma 8.13) of arXiv:2005.00645v1.
