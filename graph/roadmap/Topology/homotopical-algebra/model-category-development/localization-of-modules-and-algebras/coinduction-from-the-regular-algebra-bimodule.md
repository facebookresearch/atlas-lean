# Coinduction from the regular algebra bimodule

Let $R$ be a $q$-cofibrant commutative algebra over the sphere spectrum and $A$ an associative unital $R$-algebra with unit $\eta:R\to A$. Write $\mathcal D_R$ and $\mathcal D_A$ for the derived categories of left module spectra and $\eta^*$ for restriction of scalars. Regard $A$ as an $(R,A)$-bimodule via $\eta$ on the left and multiplication on the right.

For $N\in\mathcal D_R$ the derived function module $G(N)=\mathbf R F_R(A,N)$ is naturally a left $A$-module. Its action is precomposition with right multiplication on $A$. In tensor notation, for an acting factor $a$ and an argument $b$ the formula is

$$
(a\cdot\varphi)(b)=\varphi(ba).
$$

The notation denotes the transpose of right multiplication followed by evaluation, with derived smash products over $R$. On maps of $N$, the functor $G:\mathcal D_R\to\mathcal D_A$ acts by postcomposition. After restriction, evaluation at the unit is a natural $R$-linear map

$$
\eta^*G(N)\simeq\mathbf R F_R(\eta^*A,N)
\xrightarrow{\mathbf R F_R(\eta,N)}\mathbf R F_R(R,N)\simeq N.
$$

For $A=R$ and $\eta$ the identity this is the canonical unit identification.

## Depends on

- [Topological models for algebras over a commutative sphere algebra](algebra-models.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md): use the derived function object with the right action on its first input.

## Proof depends on

- [Replacement preserving algebraic structure](../structured-replacements.md): keep the bimodule action in the construction of derived Hom, before passing to homotopy classes.

## Sources

The action and evaluation map are derived here. For the conventions and existence of the adjoints only:

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=177),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, Proposition 3.6, p. 164 (not read; unverified); §3 conventions, p. 163 (not read; unverified).
