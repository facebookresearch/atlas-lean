# Truncated Blume–Capel weights are uniformly stable

At sufficiently low temperature, every recursively truncated Blume–Capel contour weight is uniformly exponentially small, with uniform first-derivative and finite-volume bounds.

Use the truncated weights and pressures on $U$. Put

$$
\widehat\psi_n=\max_q\widehat\psi_n^q,
\qquad
a_n^q=\widehat\psi_n-\widehat\psi_n^q,
\qquad
\tau=\tfrac12\beta\rho_0-6,
\qquad
D=4(\beta+\lVert\chi'\rVert_\infty).
$$

**Proposition (uniform stability of truncated weights).** There is $\beta_0<\infty$ such that, for $\beta>\beta_0$, one has $\tau>\tau_1(D,d)$ and there is an increasing sequence $c_n\uparrow c_\infty<\infty$ with the following properties for every $q$ and $n\ge0$.

For every class-$k$ contour $\gamma$ of type $q$, with $k\le n$,

$$
\widehat w^q(\gamma)\le e^{-\tau|\gamma|}.
$$

The maps $\lambda\mapsto\widehat w^q(\gamma)$ and $h\mapsto\widehat w^q(\gamma)$ are $C^1$ on $U$, and for $s\in\{\lambda,h\}$,

$$
\left|\frac{\partial}{\partial s}\widehat w^q(\gamma)\right|
 \le D|\gamma|^{d/(d-1)}e^{-\tau|\gamma|}.
$$

For $0\le k\le n$, the pressure approximants satisfy

$$
|\widehat\psi_{n+1}^q-\widehat\psi_k^q|
 \le\beta^{-1}e^{-\frac12\tau k^{(d-1)/d}},
\qquad
|\widehat\psi_{n+1}-\widehat\psi_k|
 \le\beta^{-1}e^{-\frac12\tau k^{(d-1)/d}}.
$$

Moreover, for every class-$k$ contour $\gamma$ of type $q$ with $k\le n$, the truncation is inactive whenever

$$
a_n^q|\operatorname{int}\gamma|^{1/d}\le\rho_0/8,
\qquad\text{in which case}\qquad
\widehat w^q(\gamma)=w^q(\gamma).
$$

If $\Lambda$ is finite and $c$-connected with $|\Lambda|\le n$, then the original restricted partition function obeys

$$
Z^q(\Lambda)
 \le \exp\!\left(
   \beta\widehat\psi_n|\Lambda|+c_n|\partial_{\mathrm{ex}}\Lambda|
 \right),
$$

and, for $s\in\{\lambda,h\}$,

$$
\left|\frac{\partial}{\partial s}Z^q(\Lambda)\right|
 \le \beta|\Lambda|
 \exp\!\left(
   \beta\widehat\psi_n|\Lambda|+c_n|\partial_{\mathrm{ex}}\Lambda|
 \right).
$$

## Depends on

- [Truncated Blume–Capel contour weights and pressures](truncated-blume-capel-contour-weights-and-pressures.md): recursive cutoff weights and finite-class pressures
- [Exponentially stable contour weights give a convergent pressure](tau-stable-contour-weights-give-a-convergent-pressure.md): pressure, derivative, and large-cluster estimates for each finite-class polymer model
- [Lattice isoperimetric bound for finite sets](lattice-isoperimetric-bound-for-finite-sets.md): conversion between contour interior volume and support size
- [Blume–Capel model, ground-state energies, and Peierls constant](blume-capel-model-ground-state-energies-and-peierls-constant.md): the surface-energy estimate entering $\tau$

## Proof depends on

- [Truncated Blume–Capel contour weights and pressures](truncated-blume-capel-contour-weights-and-pressures.md): induction on contour class and the cutoff criterion
- [Exponentially stable contour weights give a convergent pressure](tau-stable-contour-weights-give-a-convergent-pressure.md): convergent cluster expansions, Lemma 7.31's large-cluster tail, and boundary errors at every induction stage
- [Lattice isoperimetric bound for finite sets](lattice-isoperimetric-bound-for-finite-sets.md): equations (7.79), (7.85), and the lower bound on unstable-contour support size
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): comparison of original and truncated partition functions and re-summation over external unstable contours
- [Blume–Capel model, ground-state energies, and Peierls constant](blume-capel-model-ground-state-energies-and-peierls-constant.md): equation (7.40)

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, Proposition 7.34 and equations (7.64)–(7.90), especially (7.85), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
