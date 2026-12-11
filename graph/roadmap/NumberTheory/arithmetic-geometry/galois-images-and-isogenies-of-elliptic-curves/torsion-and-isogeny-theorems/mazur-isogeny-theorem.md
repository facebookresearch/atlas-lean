# Mazur's rational isogeny theorem

An elliptic curve over $\mathbb{Q}$ admits a $\mathbb{Q}$-rational cyclic isogeny of prime degree $p$ only for $p \in \{2, 3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163\}$, with $p \in \{11, 17, 19, 37, 43, 67, 163\}$ admitting only finitely many $j$-invariants.

**Theorem (Mazur, 1978, Theorem 1 — Rational isogenies of prime degree).** Let $p$ be a prime number. There exists an elliptic curve $E/\mathbb{Q}$ admitting a $\mathbb{Q}$-rational cyclic isogeny of degree $p$ (equivalently, a $G_{\mathbb{Q}}$-stable subgroup of order $p$ in $E(\overline{\mathbb{Q}})[p]$, or a non-cuspidal rational point on $X_0(p)$) if and only if

$$
p \in \{2, 3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163\}.
$$

More precisely:

1. for $p \in \{2, 3, 5, 7, 13\}$, $X_0(p)$ has genus $0$ and $Y_0(p)(\mathbb{Q})$ is infinite;
2. for $p \in \{11, 17, 19, 37, 43, 67, 163\}$, $Y_0(p)(\mathbb{Q})$ is finite and nonempty ($19, 43, 67, 163$ each yield a unique CM $j$-invariant corresponding to class-number-$1$ imaginary quadratic orders; $11$ yields $3$ rational $j$-invariants, $17$ yields $2$, and $37$ yields $2$);
3. for every other prime $p$ (including $p = 23, 29, 31$ and every $p > 37$ outside $\{43, 67, 163\}$), $X_0(p)(\mathbb{Q}) = \{0, \infty\}$ consists solely of the two cusps.

## Expansion

Mazur's proof combines the finite Mordell–Weil group of the Eisenstein quotient $\widetilde{J}$ with a formal-immersion criterion at primes of bad reduction (plus an analysis of potentially good reduction via Serre–Tate and Oort–Tate theory). Required sub-nodes include:

- finiteness of $\widetilde{J}(\mathbb{Q})$ via $p$-descent on the Eisenstein ideal (Mazur 1977, Chapter III);
- formal immersion of $X_0(N)_{\mathbb{Z}_\ell} \to \widetilde{J}_{\mathbb{Z}_\ell}$ along the cusp $\infty$ at an auxiliary prime $\ell$ ($\ell = 2$ or odd prime $\ell \ne N$);
- proof that any non-cuspidal point $x \in X_0(N)(\mathbb{Q})$ ($N \ge 11$, $N \ne 13$) must represent a curve with potentially good reduction at all primes $q \ne N$ (hence integral $j$-invariant when $N > 19, N \ne 37$, reducing via Raynaud's classification of finite flat group schemes to CM curves of class number $1$).

## Depends on

- [Mazur's Eisenstein ideal and the Eisenstein quotient](eisenstein-ideal-and-winding-quotient.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](../mod-l-and-l-adic-classification/modular-curves-for-open-subgroups.md)

## Proof depends on

- [Mazur's Eisenstein ideal and the Eisenstein quotient](eisenstein-ideal-and-winding-quotient.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](../mod-l-and-l-adic-classification/modular-curves-for-open-subgroups.md)

## Sources

- Barry Mazur, *Rational isogenies of prime degree* (with an appendix by D. Goldfeld), Inventiones Mathematicae 44 (1978), no. 2, 129–162, Theorem 1, <https://doi.org/10.1007/BF01390348>.
- Barry Mazur, *Modular curves and the Eisenstein ideal*, Publications Mathématiques de l'IHÉS 47 (1977), 33–186, <https://doi.org/10.1007/BF02684339>.
