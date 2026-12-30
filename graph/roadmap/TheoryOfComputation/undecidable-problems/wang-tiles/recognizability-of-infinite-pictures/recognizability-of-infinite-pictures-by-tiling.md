# Decision problems for Büchi tiling systems on infinite pictures are highly undecidable

For languages of infinite two-dimensional pictures recognized by Büchi tiling systems, nonemptiness is $\Sigma^1_1$-complete, while universality, and whether the language is recognized with the weaker "everywhere" or "somewhere" acceptance conditions, are $\Pi^1_2$-complete.

**Theorem.** Let $\Sigma=\{a,b\}$ and let $(T_z)_{z\in\mathbb N}$ be the numbering of [Büchi tiling systems](tiling-systems-on-infinite-pictures.md) over $\Sigma$, with $L_B(T_z)\subseteq\Sigma^{\omega,\omega}$ the language of $\omega$-pictures that $T_z$ Büchi-recognizes. Then:

1. $\{z : L_B(T_z) \ne \emptyset\}$ and $\{z : L_B(T_z)$ is infinite$\}$ are $\Sigma^1_1$-complete (Theorem 5.6 of the source);
2. $\{z : L_B(T_z) = \Sigma^{\omega,\omega}\}$ is $\Pi^1_2$-complete (Theorem 5.9), and $\{(y,z) : L_B(T_y)\subseteq L_B(T_z)\}$ and $\{(y,z) : L_B(T_y)=L_B(T_z)\}$ are $\Pi^1_2$-complete (Theorem 5.10);
3. $\{z : L_B(T_z)$ is E-recognizable$\}$ and $\{z : L_B(T_z)$ is A-recognizable$\}$ are $\Pi^1_2$-complete (Theorem 5.11).

Hence these problems lie at the first and second levels of the [analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), far beyond the halting problem. It is also $\Pi^1_2$-complete whether some [deterministic tiling system](tiling-systems-on-infinite-pictures.md) recognizes $L_B(T_z)$ with the Büchi condition, and likewise with the Muller condition (Theorem 5.13).

## Depends on

- [Tiling systems and their acceptance conditions on infinite pictures](tiling-systems-on-infinite-pictures.md), for tiling systems, their numbering and deterministic tiling systems
- [$\Sigma^1_n$-completeness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma-complete.md)
- [$\Pi^1_n$-completeness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-complete.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Acceptance of a coded run by a tiling system is arithmetical](accepting-runs-on-coded-pictures-are-arithmetical.md), for the Büchi and E cases of membership
- [Decision problems about the ω-languages of Turing machines are highly undecidable](decision-problems-for-turing-machines-on-infinite-words.md), for hardness
- [Injective reductions from Turing machines on infinite words to Büchi tiling systems](reductions-from-turing-machines-to-tiling-systems.md), for the reductions $K$ (item 1) and $H$ (the other items)
- [E-recognized picture languages are countable unions of closed sets](e-recognized-languages-are-countable-unions-of-closed-sets.md), for item 3
- [A-recognized picture languages are closed](a-recognized-languages-are-closed.md), for item 3
- [Non-universal Turing machines give non-Borel Büchi-recognizable picture languages](non-borel-languages-from-non-universal-machines.md), for item 3 and the deterministic clause

## Expansion

A good expansion adds pages, each from a source that settles it or with its proof reviewed, for the arithmetical form of A-acceptance of a coded run, which item 3 uses; for the arithmetical form of Muller acceptance of a coded run and for the recursiveness of the set of $z$ for which $T_z$ is deterministic, which the deterministic clause uses; and for the bounds that, when a tiling system $T$ is deterministic, a language $T$ recognizes with the Büchi condition is a countable intersection of open sets, and one $T$ recognizes with the Muller condition is a finite Boolean combination of such sets.

## Remarks

The source's claims beyond the statement above. Whether the complement of $L_B(T_z)$ is Büchi-recognizable is also $\Pi^1_2$-complete (Theorem 5.13, item 3), and for every nonzero countable ordinal $\alpha$, whether $L_B(T_z)$ lies in the Borel class $\Sigma^0_\alpha$, in the Borel class $\Pi^0_\alpha$, or is a Borel set, is $\Pi^1_2$-hard (Theorem 5.12).

## Sources

- O. Finkel, "Highly Undecidable Problems about Recognizability by Tiling Systems", *Fundamenta Informaticae* 91(2):305–323, 2009, doi:[10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045) (not read; unverified); read in arXiv:0811.3704v1, whose numbering is used here: Section 2 (pictures, tiling systems, Definition 2.1), Section 3 (analytical hierarchy), Lemmas 5.4, 5.5, 5.7 and 5.8, Theorems 5.6, 5.9, 5.10, 5.11, 5.12 and 5.13.
