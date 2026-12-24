# Analytic sets as nuclei of Suslin schemes of closed sets

Let $X$ be a Polish space with its collection $\mathcal F_X$ of [closed sets](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) and its [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) $\mathcal B_X$. A subset $A \subseteq X$ is [analytic](analytic-set.md) if and only if $A \in \mathcal S(\mathcal F_X)$, that is, $A$ is the nucleus of a [Suslin scheme](suslin-scheme-and-nucleus.md) of closed subsets of $X$, and equivalently if and only if $A \in \mathcal S(\mathcal B_X)$.

## Depends on

- [Analytic sets](analytic-set.md)
- [Suslin schemes and their nuclei](suslin-scheme-and-nucleus.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Analytic sets as continuous images of Polish spaces](analytic-sets-as-continuous-images-of-polish-spaces.md)
- [Borel images and preimages of analytic sets](borel-images-and-preimages-of-analytic-sets.md)
- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)

## Expansion

- Prove that for any nonempty collection $\mathcal P$ of subsets of $X$, $\mathcal S(\mathcal P)$ is closed under countable intersections (Bertsekas and Shreve, 1978, Section 7.6.1, Proposition 7.35(b), pp. 158–159).
- Prove that for any nonempty collection $\mathcal P$ of subsets of $X$, $\mathcal S(\mathcal P)$ is closed under countable unions (Bertsekas and Shreve, 1978, Section 7.6.1, Proposition 7.35(c), pp. 159–160).
- Prove that for any nonempty collection $\mathcal P$ of subsets of $X$, $\mathcal S(\mathcal S(\mathcal P)) = \mathcal S(\mathcal P)$ (Bertsekas and Shreve, 1978, Appendix B, Proposition B.2).
- Prove that if the complement of every set in $\mathcal P$ lies in $\mathcal S(\mathcal P)$, then $\sigma(\mathcal P) \subseteq \mathcal S(\mathcal P)$ (Bertsekas and Shreve, 1978, Section 7.6.1, Corollary 7.35.1, p. 160).
- Prove that every Borel subset of a Polish space $X$ belongs to $\mathcal S(\mathcal F_X)$ (Bertsekas and Shreve, 1978, Section 7.6.1, Proposition 7.36, p. 161).
- Define a regular Suslin scheme $S$ for $\mathcal P$ as one satisfying $S(\sigma_1, \dots, \sigma_n) \supseteq S(\sigma_1, \dots, \sigma_n, \sigma_{n+1})$ for every $n \ge 1$ and $(\sigma_1, \dots, \sigma_{n+1}) \in \Sigma$ (Bertsekas and Shreve, 1978, Section 7.6.1, Definition 7.17, p. 161).
- Prove that for every Suslin scheme $S$ of closed subsets of a separable metric space $(X, d)$, there exists a regular Suslin scheme $R$ of closed subsets with $N(R) = N(S)$ and $\lim_{n \to \infty} \operatorname{diam} R(\zeta_1, \dots, \zeta_n) = 0$ whenever $R(\zeta_1, \dots, \zeta_n) \neq \emptyset$ for all $n$ (Bertsekas and Shreve, 1978, Section 7.6.1, Lemma 7.22, pp. 161–162).
- Prove that a nonempty subset $A$ of a Polish space $X$ belongs to $\mathcal S(\mathcal F_X)$ if and only if $A = f(\mathcal N_1)$ for a closed subset $\mathcal N_1 \subseteq \mathcal N$ and a continuous map $f : \mathcal N_1 \to X$ (Bertsekas and Shreve, 1978, Section 7.6.1, Lemma 7.23, p. 162).
- Prove that every nonempty closed subset $\mathcal N_1 \subseteq \mathcal N$ is the image of $\mathcal N$ under a continuous map from $\mathcal N$ onto $\mathcal N_1$ (Bertsekas and Shreve, 1978, Section 7.6.1, Proposition 7.41(c), p. 166).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definition 7.16 (p. 160), Proposition 7.35, Proposition 7.36, Definition 7.17, Lemma 7.22, Lemma 7.23, and Proposition 7.41(a)–(c) (pp. 158–166), and Appendix B, Proposition B.2.
