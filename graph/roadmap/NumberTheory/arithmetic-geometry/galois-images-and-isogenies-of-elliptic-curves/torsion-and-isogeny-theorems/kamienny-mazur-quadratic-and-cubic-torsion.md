# Classification of elliptic curve torsion over quadratic and cubic fields

Over all quadratic number fields $K$, exactly $26$ finite abelian groups occur as $E(K)_{\mathrm{tors}}$ (Kenku–Momose and Kamienny), and over all cubic number fields $K$, exactly $26$ finite abelian groups occur as $E(K)_{\mathrm{tors}}$ (Derickx–Etropolski–van Hoeij–Morrow–Zureick-Brown).

**Theorem (Exact torsion classifications for degrees $d = 2$ and $d = 3$).** Let $E$ be an elliptic curve over a number field $K$.

1. (**Quadratic fields, $[K : \mathbb{Q}] = 2$ — Kenku–Momose 1988, Kamienny 1992**) The torsion subgroup $E(K)_{\mathrm{tors}}$ is isomorphic to one of precisely $26$ finite abelian groups:
   - $\mathbb{Z}/m\mathbb{Z}$ for $m \in \{1, \dots, 16, 18\}$;
   - $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2m\mathbb{Z}$ for $m \in \{1, \dots, 6\}$;
   - $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3m\mathbb{Z}$ for $m \in \{1, 2\}$ (only when $K = \mathbb{Q}(\sqrt{-3})$);
   - $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (only when $K = \mathbb{Q}(i)$).
2. (**Cubic fields, $[K : \mathbb{Q}] = 3$ — Derickx–Etropolski–van Hoeij–Morrow–Zureick-Brown 2021**) The torsion subgroup $E(K)_{\mathrm{tors}}$ is isomorphic to one of precisely $26$ finite abelian groups:
   - $\mathbb{Z}/m\mathbb{Z}$ for $m \in \{1, \dots, 16, 18, 20, 21\}$;
   - $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2m\mathbb{Z}$ for $m \in \{1, \dots, 7\}$.

(For $m = 21$, there is a unique elliptic curve up to isomorphism over a cubic field with $\mathbb{Z}/21\mathbb{Z}$ torsion; all other $25$ groups occur for infinitely many $\overline{\mathbb{Q}}$-isomorphism classes.)

## Expansion

These classifications resolve degree-$2$ and degree-$3$ points on the modular curves $X_1(N)$ and $X_1(M, N)$. Key sub-nodes include:

- Kamienny's formal immersion of $X_0(p)^{(2)}$ eliminating primes $p \ge 17$ for quadratic torsion (1992) and Parent's elimination of primes $p \ge 17$ for cubic torsion (2000/2003);
- Kenku–Momose (1988) determination of quadratic points on $X_1(M, N)$ for composite levels;
- Derickx–Etropolski–van Hoeij–Morrow–Zureick-Brown (2021) determination of all cubic points on $X_1(N)$ for the remaining intermediate levels ($N = 21, 22, 24, 25, 26, 28, 30, 32, 33, 35, 36, 39, 45, 65, 121$, and $X_1(2, 2N)$ for $N = 8, 9$) via rank-$0$ quotients, Chabauty on symmetric cubes, and the Mordell–Weil sieve.

## Depends on

- [Merel's uniform boundedness theorem for elliptic curve torsion](merel-uniform-boundedness-theorem.md)
- [Modular-curve proof of Mazur's torsion theorem](mazur-torsion-via-modular-curves.md)

## Proof depends on

- [Merel's uniform boundedness theorem for elliptic curve torsion](merel-uniform-boundedness-theorem.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](../mod-l-and-l-adic-classification/modular-curves-for-open-subgroups.md)

## Sources

- Sheldon Kamienny, *Torsion points on elliptic curves and $q$-coefficients of modular forms*, Inventiones Mathematicae 109 (1992), no. 2, 221–229, <https://doi.org/10.1007/BF01232025>.
- Monsur A. Kenku and Fumiyuki Momose, *Torsion points on elliptic curves defined over quadratic fields*, Nagoya Mathematical Journal 109 (1988), 125–149, <https://doi.org/10.1017/S0027763000002816>.
- Maarten Derickx, Anastassia Etropolski, Mark van Hoeij, Jackson S. Morrow, and David Zureick-Brown, *Sporadic cubic torsion*, Algebra & Number Theory 15 (2021), no. 7, 1837–1864, <https://doi.org/10.2140/ant.2021.15.1837>.
