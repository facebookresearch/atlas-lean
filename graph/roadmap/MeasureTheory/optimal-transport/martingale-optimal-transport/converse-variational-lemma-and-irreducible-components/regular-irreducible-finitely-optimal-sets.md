# Regular irreducible finitely optimal sets carrying a plan

Let $(\mu, \nu)$ be an irreducible pair of probability measures with $I = \{u_\mu < u_\nu\}$, let $G$ be finitely optimal for a cost $c$, and let $\pi$ be a martingale plan from $\mu$ to $\nu$ with $\pi(G) = 1$. Then there is a Borel set $G' \subseteq G \cap (I \times \bar I)$ with $\pi(G') = 1$ that is regular and irreducible on $I$ and finitely optimal.

## Depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)

## Proof depends on

- [Separation of a martingale plan at a contact point of potentials](separation-at-a-contact-point-of-potentials.md)

## Proof

Fix a Borel disintegration $(\pi_x)$ of $\pi$. Since $\pi$ is concentrated on $G \cap (I \times \bar I)$ and is a martingale plan, there is a $\mu$-null Borel set $N$ such that for $x \in I \setminus N$ the law $\pi_x$ is concentrated on $G_x$ and has barycenter $x$; then either $\pi_x = \delta_x$, or $\pi_x$ charges both $]-\infty, x[$ and $]x, \infty[$, so that $G_x$ has points on both sides of $x$. Let $G'$ be $G \cap (I \times \bar I)$ with the fibers over $N$ removed and, for the Borel set of $x$ with $\pi_x = \delta_x$, the fiber replaced by $\{x\}$. Then $G'$ is Borel, $\pi(G') = 1$, and $G'$ is regular on $I$. Every subset of a finitely optimal set is finitely optimal. If $G'$ were not irreducible on $I$, some $y \in I$ would have, for every $x \in I$, $G'_x \subseteq\, ]-\infty, y]$ or $G'_x \subseteq [y, \infty[$; by regularity $G'_x \subseteq\, ]-\infty, y]$ for $x \le y$ and $G'_x \subseteq [y, \infty[$ for $x > y$, so $\pi$ is concentrated on $]-\infty, y]^2 \cup [y, \infty[^2$, and the separation lemma gives $u_\mu(y) = u_\nu(y)$, contradicting $y \in I$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.1, Lemma A.9 and its proof.
