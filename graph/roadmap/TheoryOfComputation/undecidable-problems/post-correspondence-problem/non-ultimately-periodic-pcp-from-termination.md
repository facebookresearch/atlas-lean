# Undecidable termination with n rules makes non-ultimately periodic infinite solutions undecidable for size n + 3

If some semi-Thue system with $n$ rules has an undecidable termination problem, then no algorithm decides, for instances of the Post correspondence problem with $n + 3$ letters in their domain alphabet, whether they have an infinite solution that is not ultimately periodic.

An *instance of size $m$* is a pair $(h, g)$ of morphisms $h, g : A^* \to B^*$ of free monoids, where $A$ is an alphabet of $m$ letters and $B$ is a finite alphabet; it is given by $B$ and the $2m$ words $h(a)$ and $g(a)$ for $a \in A$, and instances are identified with natural numbers through a computable coding. An *infinite solution* of $(h, g)$ is an infinite word $\omega \in A^\omega$ such that $h(u)$ and $g(u)$ are comparable, one a prefix of the other, for every finite prefix $u$ of $\omega$, as in [the infinite Post correspondence problem](the-infinite-post-correspondence-problem.md). An infinite word $\omega = \omega_0 \omega_1 \omega_2 \cdots$, read as the sequence $i \mapsto \omega_i$, is *ultimately periodic* when it is [eventually periodic](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md): there are natural numbers $p > 0$ and $i_0$ with $\omega_{i+p} = \omega_i$ for every $i \ge i_0$.

**Theorem (Halava and Harju).** Let $n$ be a natural number, and suppose that some semi-Thue system with $n$ rules has an undecidable [termination problem](../string-rewriting-systems/termination-on-a-word.md): with its words identified with natural numbers through a computable coding, the set of words on which it terminates is not [decidable](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md). Then the set of instances of size $n + 3$ that have an infinite solution that is not ultimately periodic is not decidable.

## Remarks

The source states: "Lemma 1. If the termination problem is undecidable for n-rule semi–Thue system, then it is undecidable for instances of the PCP size n + 3 whether or not there exists an infinite solution that is not ultimately periodic." (p. 554). It defines the size of an instance as "the cardinality $|A|$ of its domain alphabet $A$" (p. 551), and ultimately periodic words by "An infinite word $\omega \in A^\omega$ is called ultimately periodic, if it can be written in the form $\omega = uv^\omega$ for some finite words $u$ and $v$." (p. 552), where $v^\omega$ stands for $\{v\}^\omega$, the set of infinite concatenations of words of a set $K \subseteq A^+$ of nonempty words (p. 552). By [a finite prefix followed by a repeating block](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic-iff-exists-append.md), these are exactly the eventually periodic infinite words of the statement.

The source's claims beyond the statement above. The proof codes the system over $\{a, b\}$ and modifies a construction of Claus: "Define the instance $(h, g)$ as above except that the letter $e$ is omitted, i.e., $h, g : (\{a, b, d\} \cup R)^* \to \{a, b, d\}^*$." (p. 554), where $R$ holds one letter for each rule. Of Claus's instances, which still have the letter $e$, the source says: "For decision problems concerning infinite solutions, the construction of Claus is not directly useful. Indeed, the instances defined above have trivial infinite solutions, for example, $d(uf)^\omega$ is always an infinite solution." (p. 554).

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)
- [Ultimately periodic sequences](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)
- [Termination of a semi-Thue system on a word](../string-rewriting-systems/termination-on-a-word.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The proof needs the form of the infinite solutions of the instance without $e$, which the source asserts without proof: "Then, necessarily $\omega = dw_1 f w_2 f \cdots$, where each $w_i$ is as in (1)." (p. 555), where (1) writes $w_i = x_{i0} t_{i1} x_{i1} \cdots t_{ip_i} x_{ip_i}$ with rule letters $t_{ij}$ and words $x_{ij}$ containing no rule letter. For the solutions of Claus's instances, which still have the letter $e$, the source refers to Claus and to Harju and Karhumäki: "It can be proved, see e.g. [2] or [7], that the solutions (if exist) of $(h, g)$ are necessarily of the form $dw_1 f w_2 f \cdots f w_m e$" (p. 554), its references [2] and [7] being V. Claus, "Some remarks on PCP(k) and related problems", *Bulletin of the EATCS* 12 (1980), pp. 54–61, and T. Harju and J. Karhumäki, "Morphisms", in *Handbook of Formal Languages*, volume 1, Springer, 1997, pp. 439–510. A good expansion adds a planned page for that form of the infinite solutions, with $w_i \to_T^* w_{i+1}$ for each $i$, from a source that proves it and with the hypotheses it needs, and links it here. Rules with an empty left side need care: for a rule $t_i = (\varepsilon, v_i)$ the source's image $g(t_i) = r_d(u_i)$ is the empty word, so in an infinite solution the letter $t_i$ can repeat without end inside one block.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Section 1, pp. 551–552 (instances, their size, infinite solutions and ultimately periodic words), and Section 3, Lemma 1 and its proof, pp. 553–555, with the construction of Claus it modifies, pp. 553–554. Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
