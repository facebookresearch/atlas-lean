# Static inverse optimal transport problem for ground-cost recovery

The static inverse optimal transport problem seeks an unknown ground cost function $c : X \times Y \to [0, \infty)$ (or interaction matrix $C \in \mathbb{R}^{n \times m}$) from an observed transport coupling $\widehat{\pi} \in \Pi(\mu, \nu)$ that is optimal (or entropically optimal) for $c$.

Let $X$ and $Y$ be compact metric spaces (or finite sets $\{1, \dots, n\}$ and $\{1, \dots, m\}$) with marginals $\mu \in \mathcal{P}(X)$ and $\nu \in \mathcal{P}(Y)$, and let $\widehat{\pi} \in \Pi(\mu, \nu)$ be an observed coupling (representing empirical matching, trade, migration, or cell-lineage transitions).

1. **Unregularized static IOT:** Find a continuous cost function $c : X \times Y \to \mathbb{R}$ within a model class $\mathcal{C}$ such that $\widehat{\pi}$ minimizes $\int_{X \times Y} c\, d\pi$ over $\Pi(\mu, \nu)$ (equivalently, $\operatorname{supp}(\widehat{\pi})$ is $c$-cyclically monotone).
2. **Entropic static IOT ($\varepsilon > 0$):** Given a regularization scale $\varepsilon > 0$ and a class $\mathcal{C} \subseteq C(X \times Y; [0, \infty))$ of bounded continuous nonnegative costs (or $\mathcal{C} \subseteq \mathbb{R}^{n \times m}$ when $X, Y$ are finite), find $c \in \mathcal{C}$ whose unique [entropic optimal transport plan](entropic-ot-existence-uniqueness-gibbs-kernel.md) $\pi_\varepsilon(c) \in \Pi(\mu, \nu)$ matches $\widehat{\pi}$ (or minimizes $D_{\mathrm{KL}}(\widehat{\pi} \,\|\, \pi_\varepsilon(c))$ over $\mathcal{C}$).

Both formulations are inherently non-unique without normalization, because adding separable functions $\alpha(x) + \beta(y)$ to $c(x, y)$ leaves every transport objective shifted by the constant $\int \alpha\, d\mu + \int \beta\, d\nu$ and hence leaves all optimal plans unchanged.

## Depends on

- [Existence, uniqueness, and Gibbs-kernel form of entropic optimal transport](entropic-ot-existence-uniqueness-gibbs-kernel.md)
- [Couplings of two measures](../monge-kantorovich-existence-theorem/couplings.md)

## Proof depends on

None.

## Sources

- A. M. Stuart and M.-T. Wolfram, [*Inverse optimal transport*](https://doi.org/10.1137/19M1261122), SIAM J. Appl. Math. 80(1) (2020), 599–619: Section 2.
- A. Galichon and B. Salanié, [*Cupid's invisible hand: social surplus and identification in matching models*](https://doi.org/10.1093/restud/rdab090), Rev. Econ. Stud. 89(5) (2022), 2600–2629: Sections 2–3.
