# Merel's uniform boundedness theorem for elliptic curve torsion

For every integer $d \ge 1$, there exists a constant $B(d)$ depending only on $d$ such that every elliptic curve $E$ over every number field $K$ of degree $[K : \mathbb{Q}] \le d$ satisfies $|E(K)_{\mathrm{tors}}| \le B(d)$.

**Theorem (Merel, 1996, Corollaire — Uniform boundedness of torsion).** For every positive integer $d \ge 1$, there exists a constant $B(d) > 0$ depending only on $d$ such that for every number field $K$ with $[K : \mathbb{Q}] \le d$ and every elliptic curve $E$ defined over $K$,

$$
\bigl|E(K)_{\mathrm{tors}}\bigr| \le B(d).
$$

More specifically, if $d > 1$, $[K : \mathbb{Q}] = d$, and $E(K)$ has a point of prime order $p$, Merel proved $p < d^{3 d^2}$ (Merel 1996, Théorème). Oesterlé's sharper bound $p \le (1 + 3^{d/2})^2$ (whose argument does not cover $(d, p) = (3, 43)$, excluded over cubic fields by Parent 2000, Théorème 1.4, and Parent 2003, Theorem 5.1) is proved in Derickx–Kamienny–Stein–Stoll (2023, (1-1)), and Parent (1999, Corollaire 1.8) bounds explicitly the order $p^n$ of a point of prime-power order.

## Expansion

Merel's proof generalizes Mazur's and Kamienny's formal immersion method from $X_0(p)$ to symmetric powers $X_0(p)^{(d)} \to J_0(p) \to J_{\mathbf{e}}(p)$ using the winding quotient $J_{\mathbf{e}}(p)$. Required sub-nodes include:

- Kamienny's formal-immersion criterion (Kamienny 1992, §3, Proposition 3.2, generalized to degree $d$ in Merel 1996, §2): linear independence of the first $d$ Hecke images $T_1 \mathbf{e}, \dots, T_d \mathbf{e}$ modulo an auxiliary prime $q$ on the winding quotient $J_{\mathbf{e}}(p)$ gives a formal immersion of $X_0(p)^{(d)}_{\mathbb{Z}_q} \to J_{\mathbf{e}}(p)_{\mathbb{Z}_q}$;
- finiteness of $J_{\mathbf{e}}(p)(\mathbb{Q})$ because $L(f, 1) \ne 0$ for every newform factor of $J_{\mathbf{e}}(p)$ (Merel 1996, §1, citing Kolyvagin–Logachëv; Kato 2004, Corollary 14.3);
- Merel's winding-element calculation expressing $\langle T_m \mathbf{e}, \omega \rangle$ via modular symbols and proving linear independence of $T_1 \mathbf{e}, \dots, T_d \mathbf{e}$ for sufficiently large primes $p$ (Merel 1996, §3), sharpened by Oesterlé to $p > (1 + 3^{d/2})^2$ outside $(d, p) = (3, 43)$ (Derickx–Kamienny–Stein–Stoll 2023, (1-1));
- Parent's uniform prime-power torsion bound completing the passage from prime orders to prime-power orders (Parent 1999, Corollaire 1.8).

## Proof depends on

- [Modular-curve proof of Mazur's torsion theorem](mazur-torsion-via-modular-curves.md)
- [Mazur's Eisenstein ideal and the Eisenstein quotient](eisenstein-ideal-and-winding-quotient.md)

## Sources

- Loïc Merel, *Bornes pour la torsion des courbes elliptiques sur les corps de nombres*, Inventiones Mathematicae 124 (1996), no. 1–3, 437–449, Théorème, Corollaire, and §1–§3, <https://doi.org/10.1007/s002220050059>.
- Sheldon Kamienny, *Torsion points on elliptic curves and $q$-coefficients of modular forms*, Inventiones Mathematicae 109 (1992), no. 1, 221–229, §3, Proposition 3.2, <https://doi.org/10.1007/BF01232025>.
- Kazuya Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295 (2004), 117–290, Corollary 14.3, <https://doi.org/10.24033/ast.639>.
- Pierre Parent, *Bornes effectives pour la torsion des courbes elliptiques sur les corps de nombres*, Journal für die reine und angewandte Mathematik 506 (1999), 85–116, Corollaire 1.8, <https://doi.org/10.1515/crll.1999.009>.
- Pierre Parent, *Torsion des courbes elliptiques sur les corps cubiques*, Annales de l'Institut Fourier 50 (2000), no. 3, 723–749, Théorème 1.4, <https://doi.org/10.5802/aif.1770>.
- Pierre Parent, *No $17$-torsion on elliptic curves over cubic number fields*, Journal de Théorie des Nombres de Bordeaux 15 (2003), no. 3, 831–838, Theorem 5.1, <https://doi.org/10.5802/jtnb.428>.
- Maarten Derickx, Sheldon Kamienny, William Stein, and Michael Stoll, *Torsion points on elliptic curves over number fields of small degree*, Algebra & Number Theory 17 (2023), no. 2, 267–308, (1-1), <https://doi.org/10.2140/ant.2023.17.267>.
