# Modular-curve proof of Mazur's torsion theorem

Mazur proved the classification of torsion subgroups $E(\mathbb{Q})_{\mathrm{tors}}$ by showing that $X_1(N)(\mathbb{Q})$ contains only cusps for every prime $N \ge 11$ and $N \in \{14, 15, 16, 18, 20, 21, 24, 25, 27, 35, 49\}$, using formal immersions from $X_0(N)$ into the rank-$0$ Eisenstein quotient $\widetilde{J}$.

**Theorem (Mazur, 1977 — Rational points on $X_1(N)$ and torsion over $\mathbb{Q}$).** For every positive integer $N \ge 1$, the modular curve $X_1(N)$ has a non-cuspidal $\mathbb{Q}$-rational point (equivalently, there exists an elliptic curve $E/\mathbb{Q}$ with a rational point of exact order $N$) if and only if

$$
N \in \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12\}.
$$

Combined with the Weil pairing constraint (if $E(\mathbb{Q})$ contains $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$, then $\mu_m \subset \mathbb{Q}^\times$, forcing $m \in \{1, 2\}$) and the determination that $X_1(2, 10)(\mathbb{Q})$ and $X_1(2, 12)(\mathbb{Q})$ consist solely of cusps (Kubert 1976), this yields Mazur's torsion theorem: $E(\mathbb{Q})_{\mathrm{tors}}$ is isomorphic to $\mathbb{Z}/n\mathbb{Z}$ ($n \in \{1, \dots, 10, 12\}$) or $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2m\mathbb{Z}$ ($m \in \{1, 2, 3, 4\}$).

## Expansion

While the statement of Mazur's torsion theorem already lives in the `mazur-s-torsion-theorem/` folder, this node records its modular-curve proof blueprint. Required sub-nodes include:

- the Weil pairing obstruction eliminating $(\mathbb{Z}/m\mathbb{Z})^2 \hookrightarrow E(\mathbb{Q})$ for all $m \ge 3$;
- the determinations that $X_1(N)(\mathbb{Q})$ for $N \in \{11, 13, 14, 15, 16, 18, 20, 21, 24, 25, 27, 35, 49\}$ and $X_1(2, 10)(\mathbb{Q})$, $X_1(2, 12)(\mathbb{Q})$ are purely cuspidal (Billing–Mahler, Ogg, Kubert 1976);
- Mazur's formal immersion of $X_0(p)_{\mathbb{Z}_\ell} \to \widetilde{J}_{\mathbb{Z}_\ell}$ along the cusp $\infty$ at an auxiliary prime $\ell \in \{2, 3\}$ ($\ell \ne p$) for primes $p \ge 17$, combined with $\#\widetilde{J}(\mathbb{Q}) < \infty$ and the fact that a rational point of order $p > (1 + \sqrt{\ell})^2$ forces multiplicative reduction at $\ell$ and specialization to a cusp mod $\ell$.

## Depends on

- [Mazur's torsion theorem](../../mazur-s-torsion-theorem/mazur-torsion.md)
- [Mazur's Eisenstein ideal and the Eisenstein quotient](eisenstein-ideal-and-winding-quotient.md)
- [Weil pairing and cyclotomic determinant of the Galois representation](../adelic-galois-representations/weil-pairing-and-cyclotomic-determinant.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](../mod-l-and-l-adic-classification/modular-curves-for-open-subgroups.md)

## Proof depends on

- [Mazur's Eisenstein ideal and the Eisenstein quotient](eisenstein-ideal-and-winding-quotient.md)
- [Weil pairing and cyclotomic determinant of the Galois representation](../adelic-galois-representations/weil-pairing-and-cyclotomic-determinant.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](../mod-l-and-l-adic-classification/modular-curves-for-open-subgroups.md)

## Sources

- Barry Mazur, *Modular curves and the Eisenstein ideal*, Publications Mathématiques de l'IHÉS 47 (1977), 33–186, Introduction and Chapter III, §5, <https://doi.org/10.1007/BF02684339>.
- Daniel S. Kubert, *Universal bounds on the torsion of elliptic curves*, Proceedings of the London Mathematical Society (3) 33 (1976), no. 2, 193–237, <https://doi.org/10.1112/plms/s3-33.2.193>.
