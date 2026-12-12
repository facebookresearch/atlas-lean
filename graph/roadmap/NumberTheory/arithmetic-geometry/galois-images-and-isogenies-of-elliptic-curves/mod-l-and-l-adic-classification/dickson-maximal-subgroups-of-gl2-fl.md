# Dickson's classification of maximal subgroups of GL_2(F_l)

For every prime $\ell \ge 5$, every proper subgroup $G \subsetneq \mathrm{GL}_2(\mathbb{F}_\ell)$ whose determinant map is surjective is either contained in a Borel subgroup, contained in the normalizer of a split or non-split Cartan subgroup, or has projective image isomorphic to $A_4$, $S_4$, or $A_5$.

**Theorem (Dickson, 1901; Serre, 1972, §2).** Let $\ell \ge 5$ be a prime and let $G \subseteq \mathrm{GL}_2(\mathbb{F}_\ell)$ be a subgroup.

1. (**Order divisible by $\ell$**) If $\ell \mid |G|$, then either $G$ contains $\mathrm{SL}_2(\mathbb{F}_\ell)$ (in particular, $G = \mathrm{GL}_2(\mathbb{F}_\ell)$ whenever $\det(G) = \mathbb{F}_\ell^\times$), or $G$ is contained in a **Borel subgroup** (the stabilizer of a $1$-dimensional subspace of $\mathbb{F}_\ell^2$, conjugate to the upper triangular matrices).
2. (**Order prime to $\ell$**) If $\ell \nmid |G|$, let $\overline{G} = G / (G \cap \mathbb{F}_\ell^\times I) \subseteq \mathrm{PGL}_2(\mathbb{F}_\ell)$ be the projective image of $G$. Then one of the following holds:
   - $\overline{G}$ is cyclic and $G$ is contained in a **split** or **non-split Cartan subgroup** ($\cong \mathbb{F}_\ell^\times \times \mathbb{F}_\ell^\times$ or $\mathbb{F}_{\ell^2}^\times$);
   - $\overline{G}$ is dihedral and $G$ is contained in the **normalizer** of a split or non-split Cartan subgroup (of index $2$ over the Cartan subgroup);
   - $\overline{G}$ is **exceptional**, isomorphic to $A_4$, $S_4$, or $A_5$ (with $A_5$ occurring only when $\ell \equiv \pm 1 \pmod{5}$).

## Proof sketch

If $\ell \mid |G|$, $G$ contains a nontrivial unipotent element of order $\ell$. If $G$ has a unique Sylow $\ell$-subgroup, its unique fixed line is $G$-invariant, placing $G$ in a Borel subgroup; if $G$ has at least two Sylow $\ell$-subgroups, two non-commuting unipotent elements of order $\ell$ generate $\mathrm{SL}_2(\mathbb{F}_\ell)$ for all $\ell \ge 5$. When $\ell \nmid |G|$, the action of $\overline{G} \subseteq \mathrm{PGL}_2(\mathbb{F}_\ell)$ on the projective line $\mathbb{P}^1(\overline{\mathbb{F}}_\ell)$ (counting fixed points via Burnside's orbit-stabilizer identity $2 - 2/|\overline{G}| = \sum_i (1 - 1/e_i)$) classifies $\overline{G}$ into cyclic, dihedral, $A_4$, $S_4$, or $A_5$, just as for finite subgroups of $\mathrm{SO}_3(\mathbb{R})$.

## Depends on

- [Split Cartan subgroup of $\mathrm{GL}_2(F)$](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/is-split-cartan-subgroup.md)
- [Nonsplit Cartan subgroup of $\mathrm{GL}_2(F)$](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/is-nonsplit-cartan-subgroup.md)

## Proof depends on

- [Subgroups of $\mathrm{GL}_2(\mathbb{F}_q)$ of order divisible by $p$ contain $\mathrm{SL}_2(\mathbb{F}_q)$ or fix a line](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/special-linear-group-le-of-dvd-card.md)
- [Dickson's classification of tame finite subgroups of $\mathrm{PGL}_2(\overline{\mathbb{F}}_p)$](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/classification-tame.md)
- [Split Cartan subgroup of $\mathrm{GL}_2(F)$](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/is-split-cartan-subgroup.md)
- [Nonsplit Cartan subgroup of $\mathrm{GL}_2(F)$](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/is-nonsplit-cartan-subgroup.md)

## Sources

- Jean-Pierre Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Inventiones Mathematicae 15 (1972), no. 4, 259–331, §2.1–§2.6, Propositions 14–16, <https://doi.org/10.1007/BF01405086>.
- Leonard Eugene Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner, 1901, Chapter XII, §239, §260, and §262, <https://archive.org/details/lineargroupswith00dickuoft>.
