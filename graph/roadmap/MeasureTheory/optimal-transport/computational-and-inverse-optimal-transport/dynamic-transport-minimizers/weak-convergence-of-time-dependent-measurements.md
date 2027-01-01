# Weak convergence of time-dependent measurements

Under the time-dependent observation hypotheses, let $u_n\in D$ converge jointly in triples and slices to $u$. Assume $\rho^n=dt\otimes\rho^n_t$ and $\rho=dt\otimes\rho_t$ with nonnegative narrowly continuous slices. Then $K_t^*\rho_t^n\rightharpoonup K_t^*\rho_t$ weakly in $Y$. For fixed $f\in Y$, $\alpha,\beta>0$ and $0<\delta\le\infty$,

$$
J_{\alpha,\beta,f}(u)\le\liminf_n J_{\alpha,\beta,f}(u_n).
$$

## Depends on

- [Time-dependent transport regularization](time-dependent-transport-regularization.md)
- [Compactness for the time-dependent objective](compactness-for-the-time-dependent-objective.md): the convergence in (4.11), not its compactness hypothesis.

## Proof depends on

- [Disintegration and the mass balance](disintegration-and-the-mass-balance.md)
- [Measurements of a narrowly continuous curve](measurements-of-a-narrowly-continuous-curve.md)
- [Convexity and lower semicontinuity of transport energy](convexity-and-lower-semicontinuity-of-transport-energy.md)

## Expansion

Bound the slice masses using the projected sources and the one-dimensional bounded variation estimate, then justify dominated convergence against each test section and weak lower semicontinuity of the squared norm.

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of measures*](https://www.numdam.org/item/10.1051/m2an/2020056.pdf), ESAIM: M2AN 54 (2020), Lemma 4.6 and (4.17)–(4.19), p. 2367, using the mass estimate (4.15) on p. 2366.
