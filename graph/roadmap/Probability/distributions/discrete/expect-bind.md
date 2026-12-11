# Expectation under a bind of probability mass functions on finite types

Let $\alpha$ and
$\beta$ be finite sets, each with a σ-algebra in which singletons are measurable, let $p$ be a
probability mass function on $\alpha$, let $f$ send each $a \in \alpha$ to a probability mass
function $f(a)$ on $\beta$, and write $\mathbb{E}_q[h]$ for the expectation of a real function $h$
under a probability mass function $q$. Let $q$ be the bind of $p$ and $f$, the law of the outcome
$b$ of the two-stage experiment that draws $a$ from $p$ and then $b$ from $f(a)$, which gives each
$b \in \beta$ the mass $q(b) = \sum_{a \in \alpha} p(a) \, f(a)(b)$. For every
$g : \beta \to \mathbb{R}$,

$$
\mathbb{E}_q[g] = \mathbb{E}_p\big[a \mapsto \mathbb{E}_{f(a)}[g]\big].
$$

## Sources

- C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd edition, American Mathematical Society; version of 4 July 2006 under the GNU Free Documentation License, Section 6.1, Theorem 6.5, which states $E(X) = \sum_j E(X \mid F_j) P(F_j)$ for events $F_1, \dots, F_r$ partitioning the sample space; the identity above is its case of the two-stage experiment, with $X = g(b)$ and $F_a$ the event that the first stage gives $a$.
