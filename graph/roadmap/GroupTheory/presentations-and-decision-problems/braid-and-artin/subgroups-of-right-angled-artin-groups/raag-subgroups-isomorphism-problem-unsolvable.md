# The isomorphism problem for finitely presented subgroups of some right-angled Artin group is unsolvable

There is a right-angled Artin group $A$ such that no algorithm decides whether two finitely presented subgroups of $A$, each given by a finite generating set and a finite presentation, are isomorphic.

A right-angled Artin group is a group with a presentation $\langle v_1, \dots, v_n \mid [v_i, v_j] = 1 \ ((i, j) \in E) \rangle$ for a set $E$ of pairs. There exists a right-angled Artin group $A$ such that the isomorphism problem for the finitely presented subgroups of $A$ is unsolvable (Theorem 1.1 of the source).

The corresponding statement for finitely generated subgroups is much easier; the point is that the subgroups are finitely presented. Since every right-angled Artin group embeds in the mapping class group of every closed surface of sufficiently high genus, the same holds there.

## Depends on


- [Group](../../../group-basics/group.md)
- [Artin group](../artin-groups/artin-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Right-angled Artin group](right-angled-artin-group.md)

## Proof depends on


- [Restricting a short exact sequence to a finite-index subgroup](finite-index-restriction-of-exact-sequence.md)
- [The square of a right-angled Artin group times a finite-rank free group](raag-square-times-free-group.md)
- [Transferring subgroup isomorphism undecidability through the product embedding](subgroup-isomorphism-embedding-transfer.md)

## Expansion

Apply the Haglund–Wise version of the Rips construction (Theorem 3.2) to a finitely generated non-abelian free group $Q$ to obtain an epimorphism $p\colon\Gamma\to Q$ with finitely generated kernel $N$ and with $\Gamma$ hyperbolic and virtually special. The construction and the implication of virtual specialness that gives a finite-index subgroup $\Gamma_0$ embedding in a right-angled Artin group $A$ remain prerequisites. The [finite-index restriction](finite-index-restriction-of-exact-sequence.md) supplies the restricted short exact sequence and shows that $N_0=N\cap\Gamma_0$ has finite index in $N$ and $Q_0=p(\Gamma_0)$ has finite index in $Q$. It remains to justify that $\Gamma_0$ is torsion-free hyperbolic, that $N_0$ is infinite and finitely generated, and that $Q_0$ is finitely generated non-abelian free. In particular, the statement of Theorem 3.2 does not by itself assert that $N$ is infinite.

The Bridson–Miller criterion (Theorem 4.1) remains a prerequisite. For an exact sequence with torsion-free hyperbolic middle group $\Gamma_0$, infinite finitely generated kernel, and non-abelian free quotient, it gives, for non-abelian free $F$, a recursive sequence of finite subsets $\Delta_i\subseteq\Gamma_0\times\Gamma_0\times F$ with finite presentations $\langle\Delta_i\mid\Theta_i\rangle$ of their generated subgroups, indexed by nonnegative integers $i$. No algorithm decides whether the group at index $i$ is isomorphic to the group at index $0$. Choose $F$ of finite rank at least two. The [product result](raag-square-times-free-group.md) identifies $A\times A\times F$ as a right-angled Artin group, and the [embedding transfer](subgroup-isomorphism-embedding-transfer.md) carries undecidability to that group by transporting the ambient generating words and retaining the subgroup presentations.

## Sources

- M. R. Bridson, "On the subgroups of right-angled Artin groups and mapping class groups", Mathematical Research Letters 20 (2013), no. 2, 203–212, https://doi.org/10.4310/MRL.2013.v20.n2.a1; read in arXiv:1205.5416v1 (Theorem 1.1 and Theorem 4.1 of arXiv:1205.5416v1).
