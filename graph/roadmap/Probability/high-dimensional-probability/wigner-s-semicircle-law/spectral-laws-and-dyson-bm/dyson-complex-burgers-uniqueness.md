# Uniqueness of the complex Burgers evolution of Cauchy transforms

Let $(\mu_t)_{0\le t\le T}$ be a weakly continuous path of probability measures on $\mathbb R$ with fixed initial measure $\mu_0$. Write $G_t(z)=\int (z-x)^{-1}\,\mu_t(dx)$. Suppose for every $t\in[0,T]$ and every nonreal $z$,

$$
G_t(z)=G_0(z)-\int_0^t G_s(z)\partial_zG_s(z)\,ds.
$$

There is at most one such path. Its Cauchy transform satisfies $G_t(z)=G_0(z-tG_t(z))$ in the upper half-plane. No density assumption on $\mu_0$ or on the path is required for this uniqueness argument.

## Depends on

- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md) (with the opposite sign for $G$)

## Proof depends on

- [Lipschitz Picard–Lindelöf flow confined to a ball](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/local-existence-and-uniqueness-for-the-chordal-l/picard-exists-ball-family-lipschitz.md)
- [Stieltjes inversion formula](stieltjes-perron-inversion-and-weak-convergence.md)

## Proof sketch

Fix $t$ and a point $z$ with $y=\operatorname{Im}z>0$. The vector field $G_s(w)$ is continuous in time and locally Lipschitz in space; in the closed half-plane $\operatorname{Im} w\ge y$ its modulus is at most $1/y$ and its derivative at most $1/y^2$. Its imaginary part is negative in the upper half-plane, so the characteristic $w'(s)=G_s(w(s))$ ending at $w(t)=z$ stays at height at least $y$ when run backward and exists through time zero. The integral equation gives $\partial_s G_s=-G_s\partial_w G_s$, so $G_s(w(s))$ is constant along this curve. Hence $w(0)=z-tG_t(z)$, giving the functional equation.

For two candidate values of $G_t(z)$ the corresponding arguments of $G_0$ lie at height at least $y$. The derivative bound along the segment between the arguments gives a bound on the difference of the two values by $t/y^2$ times that difference. For $y^2>t$, this forces equality. The identity theorem extends equality throughout the upper half-plane, and Stieltjes inversion recovers the measures. The backward argument uses only off-real Cauchy transforms, not boundary differentiability or a real characteristic through the support.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, [*An Introduction to Random Matrices*](https://doi.org/10.1017/CBO9780511801334), Cambridge University Press (2010), §4.3, Lemma 4.3.15 and Proposition 4.3.10 ([authors' draft](http://cims.nyu.edu/~zeitouni/cupbook.pdf)), for the analytic uniqueness and the resulting measure-valued evolution.
- S. Andraus and M. Katori, [*Characterizations of the hydrodynamic limit of the Dyson model*](https://arxiv.org/abs/1602.00449v1), RIMS Kôkyûroku Bessatsu B59 (2016), 157–173, Theorem I.1 and §III, proof of Theorem I.2(ii), for the characteristic equation. The uniqueness argument above uses the characteristic entirely in the half-plane.
