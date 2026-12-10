# Halmos–Savage countable domination lemma

Every dominated statistical experiment $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ admits an equivalent probability measure $\bar{P} = \sum_{j \in J} c_j P_{\theta_j}$ formed as a countable convex combination of members of the family with strictly positive weights.

Let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ be a statistical experiment with nonempty parameter set $\Theta$, and assume $\mathcal{E}$ is dominated by a $\sigma$-finite measure $\mu$ on $(\mathcal{X}, \mathcal{A})$. Then there exist a nonempty countable (finite or countably infinite) index set $J$, parameters $\{\theta_j\}_{j \in J} \subseteq \Theta$, and real weights $\{c_j\}_{j \in J}$ satisfying $c_j > 0$ for every $j \in J$ and $\sum_{j \in J} c_j = 1$, such that the probability measure

$$
\bar{P}(A) = \sum_{j \in J} c_j P_{\theta_j}(A) \qquad (A \in \mathcal{A})
$$

is equivalent to $\{P_\theta : \theta \in \Theta\}$: for every $A \in \mathcal{A}$,

$$
\bar{P}(A) = 0 \iff P_\theta(A) = 0 \quad \text{for all } \theta \in \Theta.
$$

In particular, $P_\theta \ll \bar{P}$ for every $\theta \in \Theta$, and any measurable property holding $\bar{P}$-almost everywhere holds $P_\theta$-almost everywhere simultaneously for all $\theta \in \Theta$.

## Proof sketch

Replace the $\sigma$-finite dominating measure $\mu$ by an equivalent probability measure $\nu$ on $(\mathcal{X}, \mathcal{A})$. Let $\mathcal{C}$ be the class of measurable sets $C \in \mathcal{A}$ that are contained in $\{dP_\theta/d\nu > 0\}$ for some $\theta \in \Theta$, and let $\mathcal{U}$ be the collection of countable unions of sets in $\mathcal{C}$. Choose a sequence $(U_n)_{n \ge 1} \subseteq \mathcal{U}$ with $\nu(U_n) \uparrow \sup_{U \in \mathcal{U}} \nu(U) \le 1$, and set $U_\infty = \bigcup_{n=1}^\infty U_n = \bigcup_{j \in J} C_j$ where each $C_j \subseteq \{dP_{\theta_j}/d\nu > 0\}$. Choose positive weights $c_j > 0$ summing to $1$ and define $\bar{P} = \sum_{j \in J} c_j P_{\theta_j}$. By maximality of $\nu(U_\infty)$, for every $\theta \in \Theta$ the set $\{dP_\theta/d\nu > 0\} \setminus U_\infty$ has $\nu$-measure zero, hence $P_\theta$-measure zero; meanwhile $\bar{P}(A) = 0$ forces $P_{\theta_j}(A) = 0$ for all $j \in J$, so $\nu(A \cap U_\infty) = 0$ and thus $P_\theta(A) = P_\theta(A \cap U_\infty) = 0$ for every $\theta \in \Theta$.

## Depends on

- [Statistical experiment and dominated experiment](statistical-experiment.md)
- [Radon–Nikodym derivative as a ratio of densities](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-eq-div-rn-deriv-add.md)

## Proof depends on

- [Statistical experiment and dominated experiment](statistical-experiment.md)
- [Radon–Nikodym derivative as a ratio of densities](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-eq-div-rn-deriv-add.md)

## Sources

- P. R. Halmos and L. J. Savage, "Application of the Radon–Nikodym theorem to the theory of sufficient statistics", *Annals of Mathematical Statistics* 20(2) (1949), 225–241, Lemma 7, [DOI:10.1214/aoms/1177730032](https://doi.org/10.1214/aoms/1177730032).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 20.3, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 1.4, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
