# Modular-curve proof of Mazur's torsion theorem

Mazur proved that $X_1(N)$ has only cuspidal rational points whenever it has positive genus ($N = 11$ or $N \ge 13$), using results of Kubert for low composite levels (Mazur 1977, Introduction, Theorem 7), and deduced the classification of the torsion subgroups $E(\mathbb{Q})_{\mathrm{tors}}$.

**Theorem (Mazur, 1977, Introduction, Theorem 7 — Rational points on $X_1(N)$).** For every positive integer $N \ge 1$, the modular curve $X_1(N)$ has a non-cuspidal $\mathbb{Q}$-rational point (equivalently, there exists an elliptic curve $E/\mathbb{Q}$ with a rational point of exact order $N$) if and only if

$$
N \in \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12\}.
$$

Combined with the Weil pairing constraint (if $E(\mathbb{Q})$ contains $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$, then $\mu_m \subset \mathbb{Q}^\times$, forcing $m \in \{1, 2\}$) and the determination that $X_1(2, 10)(\mathbb{Q})$ and $X_1(2, 12)(\mathbb{Q})$ consist solely of cusps (Kubert 1976), this yields [Mazur's torsion theorem](../../mazur-s-torsion-theorem/mazur-torsion.md).

## Expansion

Required sub-nodes include:

- the Weil pairing obstruction eliminating $(\mathbb{Z}/m\mathbb{Z})^2 \hookrightarrow E(\mathbb{Q})$ for all $m \ge 3$;
- the determinations that $X_1(N)(\mathbb{Q})$ for $N \in \{11, 13, 14, 15, 16, 18, 20, 21, 24, 25, 27, 35, 49\}$ and $X_1(2, 10)(\mathbb{Q})$, $X_1(2, 12)(\mathbb{Q})$ are purely cuspidal (Billing–Mahler, Ogg, Mazur–Tate, Kubert 1976);
- Mazur's formal immersion of $X_0(p)_{\mathbb{Z}_\ell} \to \widetilde{J}_{\mathbb{Z}_\ell}$ along the cusp $\infty$ at an odd auxiliary prime $\ell \ne p$ for primes $p \ge 17$, combined with $\#\widetilde{J}(\mathbb{Q}) < \infty$ and reduction analysis at $\ell$ forcing specialization to a cusp mod $\ell$.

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
