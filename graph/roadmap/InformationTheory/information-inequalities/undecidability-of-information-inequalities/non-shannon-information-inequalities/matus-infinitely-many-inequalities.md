# Matúš infinitely many information inequalities

For four random variables the closure of the entropy region is not a polyhedral cone, so no finite list of linear information inequalities describes it; Matúš proved this with an explicit infinite family of non-Shannon inequalities.

**Theorem (Matúš, 2007).** Let $\Gamma^*_4 \subseteq \mathbb{R}^{15}$ be the set of entropy vectors $(H(X_S))_{\varnothing \ne S \subseteq [4]}$ of jointly distributed discrete random variables $X_1, \ldots, X_4$ with finite entropies, and $\overline{\Gamma^*_4}$ its closure, a closed convex cone. Then $\overline{\Gamma^*_4}$ is not polyhedral: it is not the intersection of finitely many closed half-spaces. Consequently, for every $n \ge 4$ the closed convex cone $\overline{\Gamma^*_n} \subseteq \mathbb{R}^{2^n - 1}$ is not polyhedral, and no finite set of linear information inequalities on $n \ge 4$ random variables characterizes $\overline{\Gamma^*_n}$.

## Expansion

Matúš writes down an explicit infinite family of linear inequalities for four random variables, indexed by a positive integer $s$, each valid on $\overline{\Gamma^*_4}$ (they are derived by iterating the copy construction behind the Zhang–Yeung inequality). He then constructs a one-parameter family of distributions on four variables whose entropy vectors converge to a point $p$ of $\overline{\Gamma^*_4}$, and a quantitative estimate along this curve shows that the boundary of $\overline{\Gamma^*_4}$ near $p$ is curved: every neighbourhood of $p$ meets infinitely many distinct supporting hyperplanes of the cone that are needed to describe it. A polyhedral cone, in contrast, coincides near each of its points with the intersection of the finitely many facet half-spaces through that point. The case $n \ge 4$ follows because $\overline{\Gamma^*_4}$ is a linear image (a coordinate projection after restricting to four of the variables) of $\overline{\Gamma^*_n}$, and linear images of polyhedral cones are polyhedral.

Key unstated prerequisites needed before this node is ready for formalization:

- Entropic vectors, the closure of the entropy region, and the copy lemma used to derive non-Shannon inequalities.
- Matúš's infinite family of inequalities and his one-parameter family of distributions with the tangency estimate.
- Polyhedral cones: finitely many faces, local description near each point, and closure under linear images.

## Depends on

- [Zhang–Yeung non-Shannon information inequality](zhang-yeung-non-shannon-inequality.md)

## Proof depends on

- [Zhang–Yeung non-Shannon information inequality](zhang-yeung-non-shannon-inequality.md)

## Sources

- F. Matúš, "Infinitely many information inequalities", *Proceedings of the IEEE International Symposium on Information Theory* (2007), 41–44, [doi:10.1109/ISIT.2007.4557201](https://doi.org/10.1109/ISIT.2007.4557201) (the infinite family of inequalities and the theorem that the closure of the four-variable entropy region is not polyhedral).
