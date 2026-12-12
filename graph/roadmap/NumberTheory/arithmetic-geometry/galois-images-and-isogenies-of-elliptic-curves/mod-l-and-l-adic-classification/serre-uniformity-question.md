# Serre's uniformity question and eliminated subgroup types

For every non-CM elliptic curve $E$ over $\mathbb{Q}$ and every prime $\ell > 37$, if $\bar{\rho}_{E,\ell}(G_{\mathbb{Q}}) \ne \mathrm{GL}_2(\mathbb{F}_\ell)$ then the image lies inside the normalizer of a non-split Cartan subgroup, reducing Serre's uniformity question to $X_{\mathrm{ns}}^+(\ell)(\mathbb{Q})$.

**Theorem (Elimination of Borel, exceptional, and split-Cartan images for $\ell > 37$).** Let $E$ be an elliptic curve without complex multiplication over $\mathbb{Q}$, and let $\ell > 37$ be a prime. If $\bar{\rho}_{E, \ell} \colon G_{\mathbb{Q}} \to \mathrm{GL}_2(\mathbb{F}_\ell)$ is not surjective, then $\bar{\rho}_{E, \ell}(G_{\mathbb{Q}})$ is contained in the normalizer of a non-split Cartan subgroup of $\mathrm{GL}_2(\mathbb{F}_\ell)$.

Specifically, by Dickson's classification, a proper subgroup of $\mathrm{GL}_2(\mathbb{F}_\ell)$ with surjective determinant must lie in one of four maximal types; three are completely eliminated for non-CM elliptic curves over $\mathbb{Q}$ when $\ell > 37$:

1. **Borel subgroup:** ruled out for all $\ell > 37$ by Mazur's rational isogeny theorem (1978), which shows $Y_0(\ell)(\mathbb{Q})$ has no non-CM points for $\ell > 37$ (the threshold $37$ is sharp because the non-CM curves of $j$-invariant $-7 \cdot 11^3$ and $-7 \cdot 137^3 \cdot 2083^3$ admit rational $37$-isogenies; for $\ell > 37$, $Y_0(\ell)(\mathbb{Q})$ is nonempty only for $\ell \in \{43, 67, 163\}$, whose points are CM);
2. **Exceptional projective images ($A_4, S_4, A_5$):** $A_4$ and $A_5$ are impossible for every prime $\ell \ge 5$ because neither group has an index-$2$ subgroup, which would force $\det(\bar{\rho}_{E,\ell}(G_{\mathbb{Q}})) \subseteq (\mathbb{F}_\ell^\times)^2$, contradicting surjectivity of the cyclotomic character; $S_4$ is ruled out for all $\ell > 13$ (Serre 1972, §2.6; Mazur 1977, Introduction; Serre 1981, §8);
3. **Normalizer of a split Cartan subgroup:** ruled out for all primes $\ell > 13$ (and $\ell = 11$) by Bilu–Parent (2011) and Bilu–Parent–Rebolledo (2013), together with Balakrishnan–Dogra–Müller–Tuitman–Vonk (2019) for $\ell = 13$, showing every rational point on $X_{\mathrm{split}}^+(\ell)$ for $\ell \ge 11$ is either cuspidal or CM.

## Remarks

**Serre's uniformity question** (Serre 1972, §4.3; refined with explicit threshold $\ell > 37$ in Serre 1981, §8) asks whether $\bar{\rho}_{E, \ell}(G_{\mathbb{Q}}) = \mathrm{GL}_2(\mathbb{F}_\ell)$ for every non-CM elliptic curve $E/\mathbb{Q}$ and every prime $\ell > 37$. By the theorem above, this question is reduced entirely to proving that every rational point on $X_{\mathrm{ns}}^+(\ell)$ for $\ell > 37$ is CM.

## Expansion

Sub-nodes needed for expansion include:

- Serre's elimination of exceptional images ($A_4, A_5$ for $\ell \ge 5$; $S_4$ for $\ell > 13$; Serre 1972, 1981; Mazur 1977);
- Mazur's elimination of Borel subgroups for $\ell > 37$ (linked to `mazur-isogeny-theorem.md`);
- Bilu–Parent (2011) and Bilu–Parent–Rebolledo (2013) Runge's method eliminating split Cartan normalizers for $\ell \ge 11, \ell \ne 13$;
- Balakrishnan–Dogra–Müller–Tuitman–Vonk (2019) quadratic Chabauty determination of $X_{\mathrm{ns}}^+(13)(\mathbb{Q}) \cong X_{\mathrm{split}}^+(13)(\mathbb{Q})$.

## Depends on

- [Serre's open-image theorem](../adelic-galois-representations/serre-open-image-theorem.md)
- [Dickson's classification of maximal subgroups of GL_2(F_l)](dickson-maximal-subgroups-of-gl2-fl.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](modular-curves-for-open-subgroups.md)
- [Mazur's rational isogeny theorem](../torsion-and-isogeny-theorems/mazur-isogeny-theorem.md)

## Proof depends on

- [Dickson's classification of maximal subgroups of GL_2(F_l)](dickson-maximal-subgroups-of-gl2-fl.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](modular-curves-for-open-subgroups.md)
- [Mazur's rational isogeny theorem](../torsion-and-isogeny-theorems/mazur-isogeny-theorem.md)

## Sources

- Jean-Pierre Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Inventiones Mathematicae 15 (1972), no. 4, 259–331, §2.6 and §4.3, <https://doi.org/10.1007/BF01405086>.
- Jean-Pierre Serre, *Quelques applications du théorème de densité de Chebotarev*, Publications Mathématiques de l'IHÉS 54 (1981), 123–201, §8, <https://doi.org/10.1007/BF02698692>.
- Barry Mazur, *Modular curves and the Eisenstein ideal*, Publications Mathématiques de l'IHÉS 47 (1977), 33–186, Introduction, <https://doi.org/10.1007/BF02684339>.
- Yuri Bilu and Pierre Parent, *Serre's uniformity problem in the split Cartan case*, Annals of Mathematics (2) 173 (2011), no. 1, 569–584, <https://doi.org/10.4007/annals.2011.173.1.13>.
- Yuri Bilu, Pierre Parent, and Marusia Rebolledo, *Rational points on $X_0^+(p^r)$*, Annales de l'Institut Fourier 63 (2013), no. 3, 957–984, <https://doi.org/10.5802/aif.2781>.
- Jennifer S. Balakrishnan, Netan Dogra, J. Steffen Müller, Jan Tuitman, and Jan Vonk, *Explicit Chabauty–Kim for the split Cartan modular curve of level $13$*, Annals of Mathematics (2) 189 (2019), no. 3, 885–944, <https://doi.org/10.4007/annals.2019.189.3.6>.
