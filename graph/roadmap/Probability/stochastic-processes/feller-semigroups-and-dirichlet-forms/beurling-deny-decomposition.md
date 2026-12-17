# Beurling-Deny decomposition of regular Dirichlet forms

Every regular Dirichlet form splits uniquely into a strongly local diffusion part, a jump part given by a symmetric measure, and a killing part.

**Theorem (Beurling–Deny formula).** Let $(\mathcal E,\mathcal F)$ be a regular Dirichlet form on $L^2(E;m)$, where $E$ is a locally compact separable metric space and $m$ a positive Radon measure of full support. Then there exist a symmetric form $\mathcal E^{(c)}$ on $\mathcal F\cap C_c(E)$ with the strong local property ($\mathcal E^{(c)}(u,v)=0$ whenever $v$ is constant on a neighbourhood of the support of $u$), a symmetric positive Radon measure $J$ on $E\times E\setminus\operatorname{diag}$, and a positive Radon measure $k$ on $E$, all uniquely determined, such that for all $u,v\in\mathcal F\cap C_c(E)$,

$$\mathcal E(u,v)=\mathcal E^{(c)}(u,v)+\int_{E\times E\setminus\operatorname{diag}}\bigl(u(x)-u(y)\bigr)\bigl(v(x)-v(y)\bigr)J(dx,dy)+\int_Eu\,v\,dk .$$

## Expansion

Approximate the form by the forms of the resolvent kernels and identify their limits on off-diagonal sets as a symmetric jump measure. Extract the killing measure from the behaviour of the form on functions equal to one near compact sets. Show that the remainder is strongly local using the Markov property and contractions. Uniqueness follows by testing against functions with disjoint supports and functions constant near a support.

## Depends on

- [Regular symmetric form](../../markov-chains/dirichlet-forms/is-regular.md)
- [Dirichlet form](../../markov-chains/dirichlet-forms/is-dirichlet-form.md)

## Proof depends on

- [Regular symmetric form](../../markov-chains/dirichlet-forms/is-regular.md)
- [Beurling–Deny: the unit contraction operates on a closed form iff its resolvent is Markovian](../../markov-chains/dirichlet-forms/unit-contraction-operates-iff-resolvent.md)

## Sources

- M. Fukushima, Y. Oshima and M. Takeda, Dirichlet Forms and Symmetric Markov Processes, 2nd ed., de Gruyter (2011), Chapter 3, Theorem 3.2.1, <https://doi.org/10.1515/9783110218091>.
- A. Beurling and J. Deny, Espaces de Dirichlet I. Le cas elementaire, Acta Mathematica 99 (1958), 203-224, <https://doi.org/10.1007/BF02392426>.
