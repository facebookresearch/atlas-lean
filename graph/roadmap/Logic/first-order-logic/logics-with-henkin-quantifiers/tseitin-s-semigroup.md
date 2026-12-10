# Tseitin's semigroup

Tseitin's semigroup $C$ is the semigroup with five generators $a, b, c, d, e$ and seven defining relations between nonempty words.

**Definition.** $C$ is the finitely presented semigroup

$$
C = \mathrm{Sgp}\langle a, b, c, d, e \mid ac = ca,\ ad = da,\ bc = cb,\ bd = db,\ eca = ce,\ edb = de,\ cca = ccae \rangle,
$$

the quotient of the free semigroup $\{a, b, c, d, e\}^+$ of nonempty words under concatenation by the smallest congruence that contains the seven pairs of words above, as on [Semigroup presentations and the word problem](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md) and [Presented Semigroup](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/presented-semigroup.md).

## Remarks

Tseitin states: "we will prove that the equivalence problem is unsolvable in the calculus $\mathfrak{C}_1$ on the five-letter alphabet $\{a, b, c, d, e\}$ and with the following defining relations:" followed by the relations (1), $ac \longleftrightarrow ca$, $ad \longleftrightarrow da$, $bc \longleftrightarrow cb$, $bd \longleftrightarrow db$, $eca \longleftrightarrow ce$, $edb \longleftrightarrow de$ and $cca \longleftrightarrow ccae$ (§1, p. 22 of the translation). Zdanowski states: "Let $C$ be the semigroup with generators $a,b,c,d,e$, defined by the following equations: $ac = ca, ad = da, bc = cb, bd = db, eca = ce, edb = de, cca = ccae$." (p. 7), and spells the name "Ceitin" (pp. 7–8); the translation spells it "Tseytin".

## Depends on

- [Semigroup presentations and the word problem](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Presented Semigroup](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/presented-semigroup.md)

## Sources

- G. S. Tseitin, "An associative calculus with an insoluble problem of equivalence", *Trudy Matematicheskogo Instituta imeni V. A. Steklova* 52 (1958), pp. 172–189; read in the English translation by C.-F. Nyberg-Brodda, "An associative calculus with unsolvable equivalence problem", appended to C.-F. Nyberg-Brodda, "G. S. Tseytin's seven-relation semigroup with undecidable word problem", [arXiv:2401.11757v1](https://arxiv.org/abs/2401.11757v1), pp. 22–38, whose page numbers are used here (the translation does not mark the pages of the original): §1, p. 22 (the calculus $\mathfrak{C}_1$ and its relations (1)).
- K. Zdanowski, "One Henkin quantifier in the empty vocabulary suffices for undecidability", *Fundamenta Informaticae* 164(4), 2019, pp. 375–386, doi:10.3233/FI-2019-1774; read as [arXiv:1612.07154v1](https://arxiv.org/abs/1612.07154v1), the only version on arXiv, whose page numbers are used here (the published version could not be read): Section 4, p. 7 (the semigroup $C$).
