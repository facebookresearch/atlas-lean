# Level and coefficients of a quadratic twist

Let $f = \sum_{n \ge 1} a_n(f) q^n$ be a [normalized newform](../oldforms-and-level-raising/is-gamma0-newform.md) of
weight $2$ and level $N$, let $\chi$ be a primitive quadratic Dirichlet character of conductor $d$, and let
$f \otimes \chi$, a normalized newform of weight $2$ and level $N_\chi$, be the
[twist](twist-of-a-newform-by-a-quadratic-character.md) of $f$ by $\chi$.

If $\gcd(N, d^2)$ is squarefree, then $N_\chi = \operatorname{lcm}(N, d^2)$ and
$a_n(f \otimes \chi) = a_n(f) \chi(n)$ for every integer $n \ge 1$.

## Expansion

This node is still to be broken down. A good expansion states and links, each with a source that proves it:

- the twisting operator on $q$-expansions by a character and its effect on the level, which for $d$ prime to $N$
  gives the level $N d^2$ and the coefficients $a_n(f) \chi(n)$ through the explicit twist recorded on the
  [folder page](README.md);
- for $\gcd(N, d^2)$ squarefree but not $1$, the level of the twist, which needs the Atkin–Lehner theory of
  newforms at the primes dividing both $N$ and $d$.

Oesterlé recalls the statement in §2.2 from Vignéras's account, without proof.

## Depends on

- [The twist of a weight-two newform by a quadratic character](twist-of-a-newform-by-a-quadratic-character.md), for $f \otimes \chi$ and its level $N_\chi$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): §2.2 (p. 313), which says that when $\gcd(N, d^2)$ has no square factor the level $N_\chi$ is the least common multiple of $N$ and $d^2$ and the $n$-th coefficient of $f \otimes \chi$ is $a_n(f)\chi(n)$ for every integer $n \ge 1$.
- M.-F. Vignéras, *Valeur au centre de symétrie des fonctions L associées aux formes modulaires*, Séminaire Delange–Pisot–Poitou 1979–80, Birkhäuser, as cited by Oesterlé, p. 313 (not read).
