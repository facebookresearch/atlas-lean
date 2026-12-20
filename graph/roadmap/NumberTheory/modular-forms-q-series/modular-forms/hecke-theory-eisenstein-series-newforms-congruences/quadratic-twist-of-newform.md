# Twists of weight-two newforms by quadratic characters

Let $f = \sum_{n \ge 1} a_n(f) q^n$ be a normalized newform of weight $2$ and level $N$ (a newform of
weight $2$ for $\Gamma_0(N)$, eigenfunction of the Hecke operators $T_p$ for $p \nmid N$, with
$a_1(f) = 1$), and let $\varepsilon(f) \in \{\pm 1\}$ be its sign, defined by
$f(-1/(N\tau)) = -\varepsilon(f) N \tau^2 f(\tau)$. Let $\chi$ be a primitive quadratic Dirichlet character of
conductor $d$.

1. There are a unique integer $N_\chi \ge 1$ and a unique normalized newform $f \otimes \chi$ of weight $2$
    and level $N_\chi$ such that $a_p(f \otimes \chi) = a_p(f) \chi(p)$ for all but finitely many primes $p$;
    $f \otimes \chi$ is the twist of $f$ by $\chi$.
2. If $\gcd(N, d^2)$ is squarefree, then $N_\chi = \operatorname{lcm}(N, d^2)$,
    $a_n(f \otimes \chi) = a_n(f) \chi(n)$ for every $n \ge 1$, and

    $$\varepsilon(f \otimes \chi) = \chi(-N_1) \prod_{p \mid N_2} \bigl(-a_p(f)\bigr) \cdot \varepsilon(f),$$

    where $N = N_1 N_2$ with $N_1$ prime to $d$ and $N_2$ a (squarefree) divisor of $d$. In particular
    $\varepsilon(f \otimes \chi) = \chi(-N) \varepsilon(f)$ when $d$ is prime to $N$.

With $\Lambda(f, s) = N^{s/2} (2\pi)^{-s} \Gamma(s) \sum_{n \ge 1} a_n(f) n^{-s}$, the sign $\varepsilon(f)$ is the one in the
functional equation $\Lambda(f, 2 - s) = \varepsilon(f) \Lambda(f, s)$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the existence and uniqueness of the newform attached to an eigenform away from finitely many primes
  (strong multiplicity one for $\Gamma_0(N)$);
- the twisting operator on $q$-expansions by a character and its effect on the level;
- the action of the Fricke involution $\tau \mapsto -1/(N_\chi \tau)$ on the twisted form, which gives the sign;

each with a source that proves it. Oesterlé recalls the statement in §2.2 from Vignéras's account.

For $d$ prime to $N$, the twisting operator, the level $N d^2$, the coefficients $a_n(f) \chi(n)$ and the action of the Fricke
involution on the twist come from the explicit twist $\sum_{u \bmod d} \overline{\chi}(u) f(\tau + u/d)$, which is the Gauss sum
of $\overline{\chi}$ times $\sum_{n \ge 1} a_n(f) \chi(n) q^n$, without strong multiplicity one. That the twist is a newform needs
the multiplicity-one theorem of Atkin and Lehner, and the level and the sign when $\gcd(N, d^2)$ is squarefree but not $1$
need the Atkin–Lehner eigenvalues of $f$ at the primes dividing $N_2$.

## Depends on

- [Hecke operator](hecke-operators-on-q-expansions/hecke-operators/hecke-operator.md), for the eigenform condition
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for the Hecke operators $T_p$ on weight-two forms for $\Gamma_0(N)$
- [Prime number](../../../primes-primality/prime-number.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.2 (p. 313), with the definitions of §2.1 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The display of p. 313, typed from the page image of the Numdam scan (its text layer omits the formulas): « Lorsque pgcd$(N, d^2)$ est sans facteurs carrés, $N_\chi$ est le plus petit commun multiple de $N$ et $d^2$, on a $a_n(f \otimes \chi) = a_n(f)\chi(n)$ pour tout entier $n \ge 1$ et la constante $\varepsilon(f \otimes \chi)$ intervenant dans l'équation fonctionnelle de $\Lambda(f \otimes \chi, s)$ est donnée par la formule $\varepsilon(f \otimes \chi) = \chi(-N_1) . \prod_{p \mid N_2} (-a_p(f)) . \varepsilon(f)$ où l'on a écrit $N = N_1 N_2$ avec $N_1$ premier à $d$ et $N_2$ diviseur (sans facteurs carrés) de $d$ ; cette formule s'écrit plus simplement $\varepsilon(f \otimes \chi) = \chi(-N)\varepsilon(f)$ lorsque $d$ est premier à $N$. » §2.1 prints the functional equation as $\Lambda(f, 1 - s) = \varepsilon \Lambda(f, s)$; with this normalization of $\Lambda$ the symmetry is $s \mapsto 2 - s$, as in B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), 225–320, Chapter I, (7.1) (p. 231).
- M.-F. Vignéras, *Valeur au centre de symétrie des fonctions L associées aux formes modulaires*, Séminaire Delange–Pisot–Poitou 1979–80, Birkhäuser, as cited by Oesterlé, p. 313 (not read).
