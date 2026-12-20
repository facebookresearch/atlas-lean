# Splitting off an atom in the convex order

In the notation of the page on [convex order for finite measures](convex-order-of-finite-measures.md), let $\mu = \tilde\mu + \delta$ with $\tilde\mu \in \mathcal M$ and an atom $\delta = \alpha \delta_x$, $\alpha > 0$, and let $\mu \preceq_C \nu$. Let $t = \tilde\mu(\mathbb R)$, let $G$ be the quantile function of $\nu$, and for $s \in [0, t]$ let the *quantile slice* $\nu_s$ be the image of Lebesgue measure on $[s, s + \alpha]$ under $G$. Then exactly one quantile slice $\nu' = \nu_s$ has barycenter $x$, and it satisfies:

1. $\delta \preceq_C \nu'$, that is, $\nu'$ has mass $\alpha$ and barycenter $x$;
2. $\tilde\nu = \nu - \nu'$ vanishes on the interior $I$ of the smallest interval containing the support of $\nu'$.

Moreover $\tilde\mu \preceq_C \tilde\nu$.

## Depends on

- [Convex order and martingale transport plans for finite measures](convex-order-of-finite-measures.md)

## Proof depends on

- [Elementary relations in the convex order](elementary-relations-in-the-convex-order.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Proof

Let $t = \tilde\mu(\mathbb R)$ and $m = t + \alpha$. Taking $\varphi = \pm 1$ and $\varphi(u) = \pm u$ in $\mu \preceq_C \nu$ shows that $\nu$ has mass $m$ and the first moment of $\mu$.

*The case $t = 0$.* Then $\mu = \delta$, $\nu$ has mass $\alpha$ and barycenter $x$, and the only quantile slice is $\nu_0 = \nu$. It satisfies 1, and 2 because $\nu - \nu_0 = 0$, and $\tilde\mu = 0 \preceq_C 0 = \tilde\nu$.

*The case $t > 0$.* Then $0 < t < m$ and $0 < \alpha < m$. Let $G = G_\nu$ be the quantile function of $\nu$ on $]0, m]$; it is nondecreasing, finite on $]0, m[$, and integrable on $]0, m]$ since $\int |G(r)|\,dr = \int |u|\,d\nu(u)$. Put $G(0) = -\infty$ and $G(m) = \sup \operatorname{spt} \nu \in\, ]-\infty, \infty]$; only these endpoint values are infinite, and values of $G$ on null sets do not affect images of Lebesgue measure or the integrals below. For $s \in [0, t]$ let $\nu_s$ be the image of Lebesgue measure on $[s, s + \alpha]$ under $G$, with barycenter $B(s) = \alpha^{-1} \int_s^{s + \alpha} G(r)\,dr$; $B$ is continuous and nondecreasing. The support of $\nu_s$ lies in $[G(s), G(s + \alpha)]$ (in the extended reals), so the interior of the smallest interval containing it lies in $]G(s), G(s + \alpha)[$, and $\nu - \nu_s$, the image of Lebesgue measure on $[0, s] \cup [s + \alpha, m]$, is concentrated on $]-\infty, G(s)] \cup [G(s + \alpha), \infty[$.

*Existence.* $G(t)$ and $G(\alpha)$ are finite. Since $\delta \le \mu$ and $(u - G(t))^+$ is nonnegative and convex,

$$\alpha (x - G(t)) \le \int (u - G(t))^+\,d\mu(u) \le \int (u - G(t))^+\,d\nu(u) = \int_t^{m} (G(r) - G(t))\,dr = \alpha (B(t) - G(t)),$$

 so $x \le B(t)$; the function $(G(\alpha) - u)^+$ gives

$$\alpha (G(\alpha) - x) \le \int_0^\alpha (G(\alpha) - G(r))\,dr = \alpha (G(\alpha) - B(0)),$$

so $B(0) \le x$. By the intermediate value theorem some $s \in [0, t]$ has $B(s) = x$; put $\nu' = \nu_s$. It has mass $\alpha$ and barycenter $x$, so 1 holds, and by the previous paragraph $\nu - \nu_s$ vanishes on the interior $I$ of the smallest interval containing the support of $\nu_s$, so 2 holds.

*Uniqueness among the slices.* If two slices $\nu_s$, $\nu_{s'}$ with $s < s'$ both have barycenter $x$, then $0 = \alpha (B(s') - B(s)) = \int_s^{s'} (G(r + \alpha) - G(r))\,dr$ with a nonnegative integrand, so $G$ is almost everywhere constant on $[s, s' + \alpha]$ and $\nu_s = \nu_{s'}$.

*Convex order of the remainders.* $\tilde\mu$ and $\tilde\nu$ have mass $t$ and the same first moment, since $\mu, \nu$ and $\delta, \nu'$ do. By part 2 of the elementary relations it suffices to take $\varphi$ convex with linear growth. Let $\psi$ equal $\varphi$ outside $I$ and be affine on $I$, chosen convex with $\psi \ge \varphi$: if $I$ is empty, $\psi = \varphi$; if $I = ]c, d[$ is bounded, interpolate $\varphi$ at $c$ and $d$; if $I$ is a half-line, use the asymptotic slope of $\varphi$ on its unbounded side, which is finite. ($I = \mathbb R$ is impossible, as $\tilde\nu$ has mass $t > 0$ and vanishes on $I$.) Then $\psi$ is affine on the closed interval carrying $\nu'$, so $\int \psi\,d\delta = \int \psi\,d\nu'$, and

$$\int \varphi\,d\tilde\mu \le \int \psi\,d\tilde\mu = \int \psi\,d\mu - \int \psi\,d\delta \le \int \psi\,d\nu - \int \psi\,d\nu' = \int \psi\,d\tilde\nu = \int \varphi\,d\tilde\nu,$$

the last equality because $\tilde\nu$ is concentrated outside $I$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 2.3, the discussion before Lemma 2.8, inequality (5), and Lemma 2.8 with its proof. The uniqueness argument for an arbitrary splitting is written out here; the source shows uniqueness among the quantile slices.
