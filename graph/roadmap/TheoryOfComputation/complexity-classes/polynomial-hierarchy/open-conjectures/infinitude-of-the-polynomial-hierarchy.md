# Infinitude of the polynomial hierarchy

Is the polynomial hierarchy infinite? The conjecture states that $\Sigma_k^p \ne \Sigma_{k+1}^p$ for every $k \ge 0$, so that no level of the hierarchy contains all higher levels.

Let $\Sigma_0^p = \Pi_0^p = \mathsf{P}$. For $k \ge 1$, a language $L$ is in $\Sigma_k^p$ when there are a polynomial $p$ and a deterministic polynomial-time predicate $R$ such that for every $x$,

$$
x \in L \iff \exists w_1\, \forall w_2\, \exists w_3 \cdots Q_k w_k \;\; R(x, w_1, \dots, w_k) = 1 ,
$$

with each $w_i$ ranging over $\{0,1\}^{\le p(|x|)}$ and the quantifiers alternating; $\Pi_k^p$ is the class of complements of $\Sigma_k^p$ languages, and $\mathsf{PH} = \bigcup_{k \ge 0} \Sigma_k^p$. Always $\Sigma_k^p \cup \Pi_k^p \subseteq \Sigma_{k+1}^p \cap \Pi_{k+1}^p$.

**Conjecture.** For every $k \ge 0$, $\Sigma_k^p \ne \Sigma_{k+1}^p$.

If $\Sigma_k^p = \Sigma_{k+1}^p$ for some $k$, or $\Sigma_k^p = \Pi_k^p$ for some $k \ge 1$, then $\mathsf{PH} = \Sigma_k^p$ (Stockmeyer). Hence the conjecture holds if and only if $\Sigma_k^p \ne \Pi_k^p$ for every $k \ge 1$, and its case $k = 0$ is $\mathsf{P} \ne \mathsf{NP}$.

## Depends on

- [The class $\Sigma_k^p$](../../time-and-space-complexity-classes/sigma-k.md)
- [The universal levels of the polynomial hierarchy](../../time-and-space-complexity-classes/pi-k.md)
- [The polynomial hierarchy](../../time-and-space-complexity-classes/ph.md)

## Proof depends on

None.

## What would settle it

- A proof of the conjecture would separate every pair of consecutive levels; it implies $\mathsf{P} \ne \mathsf{NP}$ and $\mathsf{NP} \ne \mathsf{coNP}$.
- A refutation would exhibit a level $k$ with $\Sigma_k^p = \Sigma_{k+1}^p$. For example, $\mathsf{NP} \subseteq \mathsf{P/poly}$ would give $\mathsf{PH} = \Sigma_2^p$ (see [Karp-Lipton theorem](../../karp-lipton.md)), and $\mathsf{P} = \mathsf{NP}$ would give $\mathsf{PH} = \mathsf{P}$ (see [If P = NP then the polynomial hierarchy collapses to P](../ph-collapses.md)).

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Relative to some oracle the hierarchy is infinite (Yao), and relative to a random oracle it is infinite with probability $1$ (Håstad, Rossman, Servedio and Tan). Toda shows $\mathsf{PH} \subseteq \mathsf{P}^{\#\mathsf{P}}$, and $\mathsf{PH} \subseteq \mathsf{PSPACE}$ (see [The polynomial hierarchy is contained in PSPACE](../ph-subset-pspace.md)).

## Sources

- A. R. Meyer and L. J. Stockmeyer, "The equivalence problem for regular expressions with squaring requires exponential space", *13th Annual Symposium on Switching and Automata Theory (SWAT 1972)*, 125–129, https://doi.org/10.1109/SWAT.1972.29.
- L. J. Stockmeyer, "The polynomial-time hierarchy", *Theoretical Computer Science* 3(1) (1976), 1–22, https://doi.org/10.1016/0304-3975(76)90061-X.
- A. C.-C. Yao, "Separating the polynomial-time hierarchy by oracles", *26th Annual Symposium on Foundations of Computer Science (FOCS 1985)*, 1–10, https://doi.org/10.1109/SFCS.1985.49.
- J. Håstad, B. Rossman, R. A. Servedio and L.-Y. Tan, "An average-case depth hierarchy theorem for Boolean circuits", *Journal of the ACM* 64(5) (2017), Article 35, https://doi.org/10.1145/3095799; arXiv:1504.03398v1.
- S. Toda, "PP is as hard as the polynomial-time hierarchy", *SIAM Journal on Computing* 20(5) (1991), 865–877, https://doi.org/10.1137/0220053.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090.
