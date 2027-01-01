# The universal theory of groups of a fixed large odd composite exponent is undecidable

The universal theory of torsion groups is undecidable (Slobodskoi), and so is the universal theory of groups of any fixed sufficiently large odd non-prime exponent, and of $p$-groups for each fixed prime $p \ne 2$.

A universal sentence in the first-order language of groups is a sentence $\forall x_1 \dots \forall x_k\, \Phi$ with $\Phi$ quantifier-free; the universal theory $\mathrm{Th}_\forall(\mathcal{C})$ of a class $\mathcal{C}$ of groups is the set of universal sentences true in every group of $\mathcal{C}$, and it is decidable if some algorithm decides membership in it. The universal theory of each of the following classes is undecidable (Theorem 1.2 of the source): (a) the class of torsion groups (Slobodskoi); (b) the class of groups of any fixed sufficiently large odd exponent that is not prime (the source says "non-simple"); (c) the class of $p$-groups, for every fixed prime $p \ne 2$.

Theorem 1.2 is a corollary of a more general statement: if a class $\mathcal{C}$ of groups contains the Burnside variety $\mathfrak{B}_n$ of groups of exponent dividing $n$ for some odd non-prime $n > 2^{48}$, then $\mathrm{Th}_\forall(\mathcal{C})$ is undecidable (Theorem 2.4). The source also proves $\mathrm{Th}_\forall(\mathcal{T}) \subsetneq \mathrm{Th}_\forall(\mathcal{F})$ for the classes $\mathcal{T}$ of torsion groups and $\mathcal{F}$ of finite groups, answering a question of Dyson (Theorem 1.1).

## Depends on

- [Free Burnside groups](../../periodic-and-locally-finite-groups/free-burnside-groups/free-burnside-group.md)
- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Varieties of groups](../axiomatizable-classes-of-groups/is-variety.md)
- [The first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on


- [Finite presentation of the ambient quotient](finite-presentation-of-ambient-quotient.md)
- [The Burnside quotient survives passage to the exponent quotient](burnside-quotient-embedding.md)
- [A universal sentence detects word triviality](word-triviality-as-universal-validity.md)
- [The least prime factor does not exceed its cofactor](../../../NumberTheory/primes-primality/primality-as-having-no-factorization-into-smalle/least-prime-factor-and-cofactor.md)

## Expansion

The finite-presentation and quotient-map lemmas supply the presentation of $G_1$ and identify $B(m,n)/N$ with the embedded subgroup in the exponent-dividing-$n$ witness $H_1$. The word-to-sentence lemma supplies both directions of the equivalence between triviality of $V$ and membership of its universal sentence in $\mathrm{Th}_\forall(\mathcal C)$.

Two quoted inputs remain. Kharlampovich's theorem (Theorem 2.3) supplies, when $n=pq$ with $p\ge 3$ prime and $q$ having an odd divisor at least $665$, some $m\ge 2$ and a finitely normally generated $N\trianglelefteq B(m,n)$ for which $B(m,n)/N$ has undecidable word problem. Applying it in Theorem 2.4 uses the factorization of every odd composite $n>2^{48}$ with these bounds. The Olshanskii–Sapir embedding theorem, with Ivanov's simplification (Theorem 2.1), supplies the finitely presented ambient group $G$ for sufficiently large odd $n$: the embedded $B(m,n)$ is a Q-subgroup of $G$, and the map to $G/G^n$ is injective on it with Q-subgroup image there. The definition of a Q-subgroup is recorded separately; these existence claims are not consequences of that definition.

Clause (a) also has Slobodskoi's independent argument. The construction used in Lemma 3.1 remains a separate input: an effective family of sentences and two recursively inseparable index sets, with validity in all torsion groups on one set and a finite counterexample on the other.

## Sources

- D. Osin, "On the universal theory of torsion and lacunary hyperbolic groups", Groups – Complexity – Cryptology 1 (2009), no. 2 (the publisher metadata records no page range), https://doi.org/10.1515/GCC.2009.311; read in arXiv:0903.3978v2 (Theorems 1.1, 1.2, 2.1, 2.3 and 2.4 and Lemma 3.1 of arXiv:0903.3978v2).
