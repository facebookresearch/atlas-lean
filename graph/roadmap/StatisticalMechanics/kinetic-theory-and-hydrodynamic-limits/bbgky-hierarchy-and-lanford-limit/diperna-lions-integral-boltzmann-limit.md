# Passage to the integral Boltzmann equation

Let $(f_n)$ and $f$ be as in [weak–strong convergence of the Boltzmann collision averages](diperna-lions-weak-strong-collision-limit.md), after passing to the subsequence given there. For a source $g$, define the free-transport resolvent

$$
T^{-1}g(t,x,v)=\int_0^t g(s,x-(t-s)v,v)\,ds.
$$

Let $F=T^{-1}(A*f)$ and define the damped resolvent

$$
T_F^{-1}g=e^{-F}T^{-1}(e^Fg).
$$

Then

$$
T_F^{-1}Q^+(f,f)(t)\in L^1(\mathbb{R}^d_x\times\mathbb{R}^d_{v,\mathrm{loc}})
$$

for every $t\ge0$, and the weak limit satisfies the integral equation

$$
f(t)=f^0e^{-F(t)}+T_F^{-1}Q^+(f,f)(t).
$$

Moreover,

$$
\frac{Q^-(f,f)}{1+f},\ \frac{Q^+(f,f)}{1+f}
\in L^1_{\mathrm{loc}}(\mathbb{R}_+\times\mathbb{R}^d_x\times\mathbb{R}^d_v),
$$

and $f$ satisfies the renormalized Boltzmann equation

$$
T\beta(f)=\beta'(f)Q(f,f)
$$

for every admissible renormalization $\beta$.

## Depends on

- [Gérard's Boltzmann collision operator and entropy production](gerard-boltzmann-collision-operator-and-entropy-production.md): the collision frequency and gain and loss terms
- [DiPerna–Lions truncated Boltzmann approximations](diperna-lions-truncated-boltzmann-approximations.md): the approximation sequence, its initial data, normalized equation, and entropy-production bound
- [Weak–strong convergence of the Boltzmann collision averages](diperna-lions-weak-strong-collision-limit.md): the subsequence and strong limits entering the integral equation
- [Renormalized solutions of the inhomogeneous Boltzmann equation](diperna-lions-renormalized-solution-definition.md): the target solution concept

## Proof depends on

- [Weak compactness of normalized Boltzmann gain and loss terms](diperna-lions-collision-terms-weak-compactness.md): local integrability of the limiting normalized collision terms
- [Golse–Lions–Perthame–Sentis velocity-averaging compactness](golse-lions-perthame-sentis-velocity-averaging.md): strong compactness of the velocity averages used in Proposition 9
- [Velocity averaging for renormalized approximations](diperna-lions-renormalized-velocity-averaging.md): the limiting renormalizations and Remark 6.5
- [Tempered Boltzmann solutions and the renormalized-solution bridge](diperna-lions-tempered-renormalized-solution-bridge.md): Proposition 2, used to identify the integral limit as a renormalized solution

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §§7.3–7.4, Proposition 9 and Eqs. (7.1)–(7.13), pp. 274–276, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
