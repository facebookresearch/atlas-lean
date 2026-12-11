# Local factors of the $L$-function of $X_0(24)$ at $2$ and $3$

Let $X_0(24)$ be the modular curve of level $24$, the unique projective smooth curve over $\mathbb{Q}$ whose function field
is $\mathbb{Q}(j, j_{24})$, where $j$ is the modular invariant and $j_{24}(z) = j(24z)$, made an elliptic curve over
$\mathbb{Q}$ by the image $P_{24}$ of the cusp $i\infty$ of
[$\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md) as origin. For a prime $p$
of bad reduction of $X_0(24)$, let $\mathcal{X}$ be the Néron model of $X_0(24)$, in the weak sense, and let
$L_p(X_0(24), s)$ be $(1 - p^{-s})^{-1}$ if the fibre of $\mathcal{X}$ at $p$ is isomorphic over $\mathbb{F}_p$ to an
extension of the multiplicative group by a finite group, $(1 + p^{-s})^{-1}$ if it is isomorphic to such an extension
over $\mathbb{F}_{p^2}$ and not over $\mathbb{F}_p$, and $1$ if it is isomorphic to an extension of the additive group by a
finite group.

Then the primes of bad reduction of $X_0(24)$ are exactly $2$ and $3$, and

$$L_2(X_0(24), s) = 1, \qquad L_3(X_0(24), s) = (1 + 3^{-s})^{-1}.$$

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for the cusp $i\infty$ of $\Gamma_0(24)$

## Proof depends on

- [A minimal equation of the modular curve $X_0(24)$](minimal-weierstrass-equation-of-x0-24.md), for the reduction of $X_0(24)$ at $2$ and $3$
- [Hecke eigenvalues at $2$ and $3$ of the normalized cusp form on $\Gamma_0(24)$](hecke-eigenvalues-at-2-and-3-of-the-cusp-form-on-gamma0-24.md), for the factors $(1 - a_p(f) p^{-s})^{-1}$ they are compared with

The rest of its inputs are listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links, following Ligozat's (4.3.3) and (4.3.4)
(p. 46):

- the primes of bad reduction of $X_0(24)$: its conductor is $24$ (Théorème 1.4.2, p. 13), from Ogg's formula
  $e_p(X) = \mathrm{ord}_p(X) - \ell_p(X) + 1$ (Théorème 4.3.2, p. 46) and the table (6.3.4) (p. 71), and an elliptic curve
  over $\mathbb{Q}$ has bad reduction exactly at the primes dividing its conductor;
- the type of the fibre at $2$ and at $3$ of the Néron model of $X_0(24)$, read from its minimal equation: $(c\,5_1)$ at $2$
  and $(b_2)$ at $3$ in Néron's notation (table (6.3.4), p. 71, with Néron's table that Ligozat cites on p. 46);
- which of these fibres are extensions of the multiplicative group, split over $\mathbb{F}_p$ or only over
  $\mathbb{F}_{p^2}$, and which of the additive group, giving the local factors of §2.2 (pp. 16–17).

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  pp. 16–17, §2.2, the local factors at the primes of bad reduction, defined from the Néron model in the weak sense;
  p. 13, Théorème 1.4.2 (« Le conducteur de la courbe modulaire elliptique $X_N$ est égal à $N$. »), and p. 17 (« Lorsque $N \in \mathfrak{M}_1$, les nombres premiers $p$ de mauvaise réduction sont exactement les diviseurs premiers de $N$, d'après (1.4.2). »);
  p. 31, table (3.1.3), column $24$: $\lambda(p_1) = 0$, $\lambda(p_2) = -1$, and (« On a ainsi entièrement déterminé les facteurs locaux de la série de Dirichlet associée à $\Gamma_0(N)$, pour $p$ divisant $N$, $N \in \mathfrak{M}_1$ (cf. (2.1.3)). »), with the factors $(1 - \lambda(p).p^{-s})^{-1}$ of (2.1.3.1) at the $p$ dividing $N$ (p. 16);
  p. 46, Théorème 4.3.2 (Ogg: « L'exposant en $p$ du conducteur de $X$ est donné par : $e_p(X) = \mathrm{ord}_p(X) - \ell_p(X) + 1$. ») and (4.3.4) (« On vérifie de même, à l'aide des équations (4.2.6), que les facteurs locaux de la fonction L de la courbe modulaire elliptique $X_N$, aux nombres premiers $p$ divisant $N$ (cf. (2.2)), coïncident avec les facteurs locaux correspondants de la série de Dirichlet associée à $\Gamma_0(N)$ tels qu'ils ont été déterminés en (3.1.3). »);
  p. 71, table (6.3.4), row $24$: $\Delta = 2^8 3^2$, type of reduction $(c\,5_1)$ at $p_1 = 2$ and $(b_2)$ at $p_2 = 3$, $c_{p_1} = 4$, $c_{p_2} = 2$.
