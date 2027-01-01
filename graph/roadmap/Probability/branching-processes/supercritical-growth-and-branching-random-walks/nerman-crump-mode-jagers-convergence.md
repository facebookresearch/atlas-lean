# Nerman's theorem for supercritical Crump-Mode-Jagers processes

For supercritical Crump–Mode–Jagers processes, population counts weighted by a random characteristic with an exponential envelope grow like $e^{\alpha t}$ times the limit of the intrinsic martingale.

**Theorem (Nerman).** Consider a Crump–Mode–Jagers branching process started from one ancestor born at time $0$, in which each individual $x$ born at time $\sigma_x$ has a reproduction point process $\xi_x$ on $(0,\infty)$ (ages at which it bears children), i.i.d. over individuals, with intensity measure $\mu=\mathbb E\xi$. Assume:

1. $\mu$ is non-lattice and there is a Malthusian parameter $\alpha>0$ with $\int_0^\infty e^{-\alpha t}\mu(dt)=1$;
2. $\int_0^\infty e^{-\lambda t}\mu(dt)<\infty$ for some $\lambda<\alpha$;
3. with $\hat\xi=\int_0^\infty e^{-\alpha t}\xi(dt)$, $\mathbb E[\hat\xi\log^+\hat\xi]<\infty$.

Let $\beta=\int_0^\infty te^{-\alpha t}\mu(dt)\in(0,\infty)$ and let $W$ be the almost sure limit of the intrinsic martingale. Let $\phi$ be a random characteristic: a nonnegative process with càdlàg paths, $\phi(s)=0$ for $s<0$, such that the pairs $(\xi_x,\phi_x)$ are i.i.d. over individuals, and suppose that $\mathbb E\bigl[\sup_{s\ge0}e^{-\lambda s}\phi(s)\bigr]<\infty$ for some $\lambda<\alpha$. With $Z^\phi_t=\sum_x\phi_x(t-\sigma_x)$,

$$e^{-\alpha t}Z^\phi_t\to\frac{\int_0^\infty e^{-\alpha s}\,\mathbb E\phi(s)\,ds}{\beta}\,W\qquad\text{almost surely as }t\to\infty,$$

and $\Pr(W>0)$ equals the probability of survival.

Here $(\xi,\phi)$ denotes a pair with the common law of the individual marks. Write
$\log^+ u=\max(\log u,0)$ for $u>0$, with $0\log^+0=0$. Survival means that every
generation is nonempty. For $t\ge0$, the intrinsic martingale counts the coming generation:

$$
W_t=\sum_{x:\,\sigma_{p(x)}\le t<\sigma_x} e^{-\alpha\sigma_x},
$$

where $x$ ranges over non-root individuals and $p(x)$ is the parent of $x$. The information
at time $t$ consists of the marks of the individuals born by $t$.

## Expansion

The missing results are the conditional expectation formula for the coming generation
in terms of the generation martingale limit, the renewal equation for the mean count,
admissibility of the discounted mean count and its input, and the non-lattice key renewal
theorem for $e^{-\alpha t}\mu(dt)$. The almost sure limit also needs a uniform bound on
the contribution of old individuals, a strong law for independent subtrees and error
bounds for truncated characteristics.

## Depends on

- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)

## Proof depends on

- [Biggins' martingale convergence theorem for branching random walk](biggins-martingale-convergence-theorem.md)
- [Independence of disjoint blocks of independent σ-algebras](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Uniform integrability of conditional expectations](../../martingales/uniform-integrability/uniform-integrable-cond-exp.md)
- [Lévy's upward theorem](../../martingales/levy-s-upward-theorem/levy-upward-theorem.md)
- [A Cramér root makes the tilted measure a probability measure](../../point-processes/renewal-limits-nonlattice-constants-versus-latti/is-probability-measure-tilted-of-integra.md)
- [Admissible pair for the key renewal theorem](../../point-processes/renewal-limits-nonlattice-constants-versus-latti/key-renewal-admissible.md)
- [Nonlattice constant identification assuming the key renewal theorem](../../point-processes/renewal-limits-nonlattice-constants-versus-latti/tendsto-scaled-of-key-renewal.md)

## Sources

- O. Nerman, On the convergence of supercritical general (C-M-J) branching processes, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 57 (1981), 365-395, Theorem 5.4, <https://doi.org/10.1007/BF00534830>.
