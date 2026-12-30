# Satisfiability of weakly expressible properties reduces to monotiling

Whether a weakly expressible property of functions on a finitely generated abelian group $G$ is satisfiable can be translated, by an algorithm, into whether one finite tile tiles a set $G \times E'$ inside a group $G \times H'$ with $H'$ finite.

**Lemma (Greenfeld and Tao).** Let $G = \mathbb{Z}^d \times G_1$, where $d \ge 0$ and $G_1$ is a finite [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) given as a product of cyclic groups. Take [witnesses](expressible-and-weakly-expressible-properties.md) of weakly expressible $(G, (H_u)_{u \in U})$-properties, for all finite families $(H_u)_{u \in U}$ of finite abelian groups, and triples $(H', E', F)$ of a finite abelian group $H'$, a set $E' \subseteq H'$ and a finite set $F \subseteq G \times H'$, given as on the page on [translational tilings](translational-tilings-by-finitely-many-tiles.md), all coded by natural numbers through codings computable in both directions. There is a function $f \colon \mathbb{N} \to \mathbb{N}$ computed by a [multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) on binary representations that sends the code of every witness of a weakly expressible property $P$ to the code of a triple $(H', E', F)$ such that $F$ tiles $G \times E'$ if and only if $P$ is satisfiable.

## Depends on

- [Expressible and weakly expressible properties](expressible-and-weakly-expressible-properties.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A good expansion links a page for the translation of a system of functional equations with subsets for $(G, H)$ into a system of tiling equations in $G \times H$ whose solutions are exactly the graphs $\{(x, \alpha(x)) : x \in G\}$ of the system's solutions $\alpha$ (proof of Proposition 6.3 (i), pp. 35–36), and a page for the merging, by an algorithm, of a finite system of tiling equations of this kind into one tiling equation, for a set $G \times E'$ in a group $G \times H'$, that is solvable exactly when the system is, which the source takes from Theorem 1.15 of Greenfeld and Tao's paper on tilings with two tiles (see Sources).

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Proposition 6.3 (iii) with the proof of Proposition 6.3 (pp. 35–36), and Definition 6.1 (pp. 33–35), in the numbering of that version. The source states the proposition for an arbitrary finitely generated abelian group $G$; the page fixes a presentation $\mathbb{Z}^d \times G_1$ of $G$ to code its elements. The statement of Proposition 6.3 says that $F$ tiles $E'$, while its proof produces a tiling equation for $G \times E'$, which is the set the page names.
- R. Greenfeld and T. Tao, "Undecidable translational tilings with only two tiles, or one nonabelian tile", *Discrete & Computational Geometry*, 2023, doi:[10.1007/s00454-022-00426-4](https://doi.org/10.1007/s00454-022-00426-4): Theorem 1.15, as cited in the proof of Proposition 6.3 of the paper above (not read; unverified).
