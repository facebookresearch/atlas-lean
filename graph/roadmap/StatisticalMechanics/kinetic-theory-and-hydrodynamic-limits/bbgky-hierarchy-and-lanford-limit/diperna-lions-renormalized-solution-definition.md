# Renormalized solutions of the inhomogeneous Boltzmann equation

Let $d \ge 1$, let $Q=Q^+-Q^-$ be [Gérard's Boltzmann collision operator](gerard-boltzmann-collision-operator-and-entropy-production.md), and write

$$
T = \partial_t + v \cdot \nabla_x.
$$

A nonnegative function $f$ satisfying

$$
f\in L^1\big((0,T_0)\times\mathbb{R}^d_x\times\mathbb{R}^d_v\big)
\qquad\text{for every }T_0>0
$$

is a *renormalized solution* of the Boltzmann equation if

$$
\frac{Q^+(f,f)}{1+f},\ \frac{Q^-(f,f)}{1+f}
\in L^1_{\mathrm{loc}}(\mathbb{R}_+ \times \mathbb{R}^d_x \times \mathbb{R}^d_v)
$$

and, for every Lipschitz function $\beta : \mathbb{R}_+ \to \mathbb{R}$, differentiable on $\mathbb{R}_+$, for which there is a constant $C$ such that

$$
|\beta'(s)| \le \frac{C}{1+s}
$$

for every $s \ge 0$, one has

$$
T\beta(f) = \beta'(f)Q(f,f)
$$

in the sense of distributions.

## Depends on

- [Gérard's Boltzmann collision operator and entropy production](gerard-boltzmann-collision-operator-and-entropy-production.md): the general-dimensional gain and loss terms

## Proof depends on

None; this is a definition.

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §2.2, Definition 2, p. 265, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
