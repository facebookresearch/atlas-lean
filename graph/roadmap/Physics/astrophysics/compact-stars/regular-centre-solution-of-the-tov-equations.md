# Regular-centre solutions of the Tolman–Oppenheimer–Volkoff equations

Near the centre of a static spherical star, the Tolman–Oppenheimer–Volkoff equations with any admissible central pressure have exactly one continuously differentiable solution that is regular at the centre.

Let $G, c > 0$ and let $p$ be an equation of state in the class $\mathcal E$: $p : [0, \infty) \to [0, \infty)$ continuously differentiable with (i) $p(n) > 0$ for $n > 0$, (ii) $p$ increasing, (iii) a constant $\gamma_1 > 4/3$ with $n\,p'(n)/p(n) \ge \gamma_1$ for all small enough $n > 0$, and (iv) rest-mass energy per particle $e_0 > 0$; its energy density is $\varepsilon(n) = n e_0 + n\int_0^n p(\nu)\,\nu^{-2}\,d\nu$, and $\varepsilon$ is regarded as a function of the pressure through $n$. Fix a central particle density $n_c > 0$ and put $p_c = p(n_c)$.

**Statement.** There are $R > 0$ and exactly one pair of continuously differentiable functions $P, m : (0, R) \to \mathbb R$ such that, for $0 < r < R$, $2Gm(r)/(rc^2) < 1$ and

$$
\frac{dP}{dr} = -\frac{G\big(\varepsilon(P) + P\big)\big(m c^2 + 4\pi r^3P\big)}{c^4\,r^2\big(1 - 2Gm/(rc^2)\big)}, \qquad \frac{dm}{dr} = \frac{4\pi r^2\varepsilon(P)}{c^2},
$$

with $m(r) \to 0$ and $P(r) \to p_c$ as $r \to 0$.

## Depends on

None.

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Sources

- E. Chavez Nambo and O. Sarbach, *Static spherical perfect fluid stars with finite radius in general relativity: a review*, published in Revista Mexicana de Física E 18 (2021), 020208 (as the arXiv listing records); read in [arXiv:2010.02859v2](https://arxiv.org/abs/2010.02859v2), Section II D (conditions (i)–(iv)), Section III, Theorem 2 (stated there for the dimensionless form, Eq. (57), of the equation, proved by rewriting it as a fixed-point problem and applying the contraction mapping principle, their Theorem 1).
