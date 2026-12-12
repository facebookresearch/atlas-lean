# Level, coefficients and sign of a quadratic twist of conductor prime to the level

Let $f = \sum_{n \ge 1} a_n(f) q^n$ be a [normalized newform](../oldforms-and-level-raising/is-gamma0-newform.md) of
weight $2$ and level $N$, let $\chi$ be a primitive quadratic Dirichlet character of conductor $d$ with $d$ prime to
$N$, and let $f \otimes \chi$, of level $N_\chi$, be the [twist](twist-of-a-newform-by-a-quadratic-character.md) of $f$
by $\chi$. With the sign $\varepsilon(g) \in \{\pm 1\}$ of a normalized newform $g$ of weight $2$ and level $Q$
defined by $g(-1/(Q\tau)) = -\varepsilon(g) Q \tau^2 g(\tau)$, as on the [sign](sign-of-a-quadratic-twist.md) page:

1. $N_\chi = N d^2$;
2. $a_n(f \otimes \chi) = a_n(f) \chi(n)$ for every integer $n \ge 1$;
3. $\varepsilon(f \otimes \chi) = \chi(-N) \varepsilon(f)$.

This is the case $\gcd(d, N) = 1$ of the pages on the
[level and coefficients](level-and-coefficients-of-a-quadratic-twist.md) and on the
[sign](sign-of-a-quadratic-twist.md) of a quadratic twist: then $\gcd(N, d^2) = 1$ is squarefree,
$\operatorname{lcm}(N, d^2) = N d^2$, $N_1 = N$, $N_2 = 1$, and the product over the primes dividing $N_2$ is empty.

## Depends on

- [The twist of a weight-two newform by a quadratic character](twist-of-a-newform-by-a-quadratic-character.md), for $f \otimes \chi$ and its level $N_\chi$
- [Sign of a quadratic twist](sign-of-a-quadratic-twist.md), for the sign $\varepsilon$

## Proof depends on

- [Level and coefficients of a quadratic twist](level-and-coefficients-of-a-quadratic-twist.md), for items 1 and 2, with $\gcd(N, d^2) = 1$
- [Sign of a quadratic twist](sign-of-a-quadratic-twist.md), for item 3, with $N_1 = N$ and $N_2 = 1$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): §2.2 (p. 313), which notes that the sign formula reduces to $\varepsilon(f \otimes \chi) = \chi(-N)\varepsilon(f)$ when $d$ is prime to $N$; items 1 and 2 are the case $\gcd(N, d^2) = 1$ of the level and the coefficients given there.
