# Non-ultimately periodic infinite solutions of size-6 PCP instances are undecidable

No algorithm decides, for an instance of the Post correspondence problem with six letters in its domain alphabet, whether it has an infinite solution that is not ultimately periodic.

An instance of size $6$ is a pair $(h, g)$ of morphisms $h, g : A^* \to B^*$ of free monoids, where $A$ is an alphabet of $6$ letters and $B$ is a finite alphabet; it is given by $B$ and the $12$ words $h(a)$ and $g(a)$ for $a \in A$, and instances are identified with natural numbers through a computable coding. An *infinite solution* of $(h, g)$ is an infinite word $\omega \in A^\omega$ such that $h(u)$ and $g(u)$ are comparable, one a prefix of the other, for every finite prefix $u$ of $\omega$, as in [the infinite Post correspondence problem](the-infinite-post-correspondence-problem.md). An infinite word $\omega = \omega_0 \omega_1 \omega_2 \cdots$, read as the sequence $i \mapsto \omega_i$, is *ultimately periodic* when it is [eventually periodic](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md): there are natural numbers $p > 0$ and $i_0$ with $\omega_{i+p} = \omega_i$ for every $i \ge i_0$.

**Theorem (Halava and Harju).** The set of instances of size $6$ that have an infinite solution that is not ultimately periodic is not [decidable](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "Corollary 1. It is undecidable for an instance $I$ of size 6 of the PCP whether or not $I$ has an infinite solution that is not ultimately periodic." (p. 555), and derives it from its Lemma 1 and Theorem 1: "With Theorem 1, the previous lemma yields a nice corollary." (p. 555). It defines ultimately periodic words by "An infinite word $\omega \in A^\omega$ is called ultimately periodic, if it can be written in the form $\omega = uv^\omega$ for some finite words $u$ and $v$." (p. 552), where $v^\omega$ stands for $\{v\}^\omega$, the set of infinite concatenations of words of a set $K \subseteq A^+$ of nonempty words (p. 552). By [a finite prefix followed by a repeating block](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic-iff-exists-append.md), these are exactly the eventually periodic infinite words of the statement.

The source's claims beyond the statement above. Without the restriction to solutions that are not ultimately periodic, the source proves "Corollary 2. It is undecidable whether or not an instance of size 9 of the PCP has an infinite solution." (p. 556): [the infinite Post correspondence problem is undecidable for instances of size 9](the-infinite-post-correspondence-problem-is-unde.md).

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)
- [Ultimately periodic sequences](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidable termination with n rules makes non-ultimately periodic infinite solutions undecidable for size n + 3](non-ultimately-periodic-pcp-from-termination.md)
- [A three-rule semi-Thue system has an undecidable termination problem](../string-rewriting-systems/three-rule-semi-thue-undecidable-termination.md)

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Section 1, pp. 551–552 (instances, their size, infinite solutions and ultimately periodic words), Section 3, Corollary 1, p. 555, from Lemma 1, p. 554, and Theorem 1, p. 553 (the result of Matiyasevich and Sénizergues), and Corollary 2, p. 556 (instances of size 9). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
