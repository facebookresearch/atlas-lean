# Relative property (T) for the pair (SL_2(R) semidirect R^2, R^2)

The pair $(\mathrm{SL}_2(\mathbb{R}) \ltimes \mathbb{R}^2, \mathbb{R}^2)$ has Kazhdan's relative property (T): every unitary representation of $\mathrm{SL}_2(\mathbb{R}) \ltimes \mathbb{R}^2$ with enough almost-invariant vectors has a nonzero $\mathbb{R}^2$-invariant vector.

Let $G$ be a locally compact group and $H \le G$ a closed subgroup. The pair **$(G, H)$ has relative property (T)** if there exist a compact subset $Q \subseteq G$ and $\varepsilon > 0$ such that every continuous unitary representation $(\pi, \mathcal{H})$ of $G$ with a $(Q, \varepsilon)$-invariant vector has a nonzero **$H$-invariant** vector.

**Theorem (Kazhdan, 1967).** The pair $(\mathrm{SL}_2(\mathbb{R}) \ltimes \mathbb{R}^2, \mathbb{R}^2)$, for the standard linear action of $\mathrm{SL}_2(\mathbb{R})$ on $\mathbb{R}^2$, has relative property (T).

**Proof outline (spectral-measure argument on the Pontryagin dual).** Let $(\pi, \mathcal{H})$ be a continuous unitary representation of $G = \mathrm{SL}_2(\mathbb{R}) \ltimes \mathbb{R}^2$ that almost has $G$-invariant vectors, and assume $\mathcal{H}^{\mathbb{R}^2} = \{0\}$. By the SNAG theorem, $\pi|_{\mathbb{R}^2}$ determines a projection-valued measure $P$ on $\widehat{\mathbb{R}^2} \cong \mathbb{R}^2$ with $P(\{0\}) = 0$. Almost-invariant unit vectors $\xi_n$ give probability measures $\mu_n(E) = \langle P(E)\xi_n, \xi_n \rangle$ on $\mathbb{R}^2 \setminus \{0\}$ that are asymptotically $\mathrm{SL}_2(\mathbb{R})$-invariant; a limit gives an $\mathrm{SL}_2(\mathbb{R})$-invariant mean on $\mathbb{R}^2 \setminus \{0\}$, which pushes forward to an invariant mean on $\mathbb{RP}^1$. No such mean exists, a contradiction.

## Depends on

- [Almost-invariant vectors and Kazhdan's property (T) for locally compact groups](almost-invariant-vectors-and-kazhdan-property-t.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

- [Almost-invariant vectors and Kazhdan's property (T) for locally compact groups](almost-invariant-vectors-and-kazhdan-property-t.md)

## Sources

- D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed subgroups*, Functional Analysis and Its Applications 1 (1967), 63–65, [DOI 10.1007/BF01075866](https://doi.org/10.1007/BF01075866).
- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs 11, Cambridge University Press, 2008, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749), Chapter 1, Corollary 1.4.13.
