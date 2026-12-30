# Extremal conditional independence from one conditioning coordinate

Let $Y$ be a [multivariate Pareto vector](multivariate-pareto-distribution.md) on $\mathcal L = \{y \in [0, \infty)^d : \|y\|_\infty \gt 1\}$, with $V = \{1, \dots, d\}$, whose exponent measure $\Lambda$ has a Lebesgue density $\lambda$ that is positive and continuous on $(0, \infty)^d$. For nonempty $I \subseteq V$ let $\lambda_I(y_I) = \int_{[0, \infty)^{d - |I|}} \lambda(y)\, dy_{V \setminus I}$, for $y_I \in (0, \infty)^{|I|}$, be the marginal of $\lambda$ on the coordinates in $I$, and assume that each $\lambda_I$ is positive and continuous on $(0, \infty)^{|I|}$. For $k \in V$ let $Y^{(k)}$ be $Y$ conditioned on $\{Y_k \gt 1\}$.

**Theorem (Engelke and Hitz).** Let $A$, $B$, $C$ be nonempty disjoint subsets of $V$ with $A \cup B \cup C = V$. The following are equivalent:

1. $Y_A$ and $Y_B$ are [extremally conditionally independent](extremal-conditional-independence.md) given $Y_C$, that is, $Y^{(k)}_A$ and $Y^{(k)}_B$ are conditionally independent given $Y^{(k)}_C$ for every $k \in V$;
2. $Y^{(k)}_A$ and $Y^{(k)}_B$ are conditionally independent given $Y^{(k)}_C$ for some $k \in C$;
3. for every $y \in \mathcal L \cap (0, \infty)^d$,

    $$\lambda(y) = \frac{\lambda_{A \cup C}(y_{A \cup C})\, \lambda_{B \cup C}(y_{B \cup C})}{\lambda_C(y_C)}.$$

## Expansion

Pages needed: the density of $Y^{(k)}$, which equals $\lambda$ on $\{y \in \mathcal L : y_k \gt 1\}$, and its marginals, which equal $\lambda_I$ there when $k \in I$ (§3, pp. 7–8); the homogeneity of $\lambda_I$ of order $-(|I| + 1)$ (§2.2, p. 4); and the criterion under which a positive density on a product space is a product of a function of $y_{A \cup C}$ and a function of $y_{B \cup C}$ exactly when it makes the coordinates in $A$ and $B$ conditionally independent given those in $C$, which the source cites from Lauritzen, *Graphical models*, Oxford University Press, 1996, Chapter 3 (not read; unverified).

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)

## Proof depends on

None.

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: the exponent measure density and its marginals (§2.2, pp. 4–5); the vectors $Y^{(k)}$ and their densities (§3, pp. 7–8); Definition 1 and Proposition 1 (§3, p. 8); the proof of Proposition 1 (Appendix F, pp. 28–29). <https://arxiv.org/abs/1812.01734v2>
