# Time-dependent transport regularization

Use the time-dependent observation hypotheses. For data $f\in Y$, weights $\alpha,\beta>0$ and transport parameter $0<\delta\le\infty$, the objective for $u=(\rho,m,\mu)\in D$ of finite transport energy is

$$
J_{\alpha,\beta,f}(u)=\tfrac12\|K_t^*\rho_t-f(t)\|_Y^2+\alpha B_\delta(u)+\beta\|\rho\|_{\mathcal M(X)}.
$$

Here $\rho=dt\otimes\rho_t$ uses the narrowly continuous nonnegative representative, and the last norm is total variation. Set the objective to $+\infty$ otherwise. Minimization is over measure triples, with no fixed initial or final measure.

## Depends on

- [Transport energy with a source](transport-energy-with-a-source.md)
- [Time-dependent observation spaces](time-dependent-observation-spaces.md)
- [Continuous slices of a transport solution](continuous-slices-of-a-transport-solution.md)

## Proof depends on

- [Disintegration and the mass balance](disintegration-and-the-mass-balance.md)
- [Measurements of a narrowly continuous curve](measurements-of-a-narrowly-continuous-curve.md)

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of measures*](https://www.numdam.org/item/10.1051/m2an/2020056.pdf), ESAIM: M2AN 54 (2020), Definition 4.1, (4.2), Proposition 4.3 and its proof, pp. 2363–2365.
