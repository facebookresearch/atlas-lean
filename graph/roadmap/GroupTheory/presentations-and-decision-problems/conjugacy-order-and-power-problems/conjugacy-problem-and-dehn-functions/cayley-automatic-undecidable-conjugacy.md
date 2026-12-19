# Some Cayley automatic group has undecidable conjugacy problem

There are Cayley automatic groups with undecidable conjugacy problem; consequently Cayley automatic groups need not be Cayley biautomatic.

A finitely generated group $G$ with finite generating set $S$ is Cayley automatic (Kharlampovich, Khoussainov and Miasnikov) if there are a finite alphabet $\Sigma$, a regular language $L \subseteq \Sigma^*$ and a bijection $\psi\colon L \to G$ such that for each $s \in S$ the relation $\{(u, v) \in L^2 : \psi(v) = \psi(u) s\}$ is recognized by a synchronous two-tape finite automaton; unlike for automatic groups, the words of $L$ need not be words in the generators. There are Cayley automatic groups with undecidable conjugacy problem (Theorem 2 of the source).

Since Cayley biautomatic groups have decidable conjugacy problem, there are Cayley automatic groups that are not Cayley biautomatic.

## Depends on

- [Group](../../../group-basics/group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Cayley biautomatic group](cayley-biautomatic-group.md)

## Proof depends on

- [Some free-abelian-by-free groups with fibre of rank four have unsolvable conjugacy problem](../conjugacy-problem-in-group-extensions/free-abelian-by-free-unsolvable-conjugacy.md)
- [Semidirect products of finite-rank free abelian groups by finite-rank free groups are Cayley automatic](free-abelian-by-free-cayley-automatic.md)
- [Cayley biautomatic groups have decidable conjugacy problem](cayley-biautomatic-decidable-conjugacy.md)

## Expansion


The [rank-four undecidability result](../conjugacy-problem-in-group-extensions/free-abelian-by-free-unsolvable-conjugacy.md) supplies a group of the form $\mathbb{Z}^4 \rtimes F_n$ with undecidable conjugacy problem. [Automaticity of free-abelian-by-free groups](free-abelian-by-free-cayley-automatic.md) applies to that witness, and [decidability of conjugacy in Cayley biautomatic groups](cayley-biautomatic-decidable-conjugacy.md) excludes Cayley biautomaticity (arXiv:1108.2759v1, §1, p. 2, Theorems 4, 6 and 7). The rank-four construction, the fixed-matrix automata used in Theorem 6, and the conjugacy algorithm behind Theorem 7 are invoked rather than developed here. The examples are not automatic in the usual sense: within this family, subexponential Dehn function implies decidable conjugacy (Theorem 9, §1, p. 2; proof in §3, pp. 5–6).

## Sources

- A. Miasnikov and Z. Šunić, "Cayley graph automatic groups are not necessarily Cayley graph biautomatic", Language and Automata Theory and Applications (LATA 2012), Lecture Notes in Computer Science 7183 (2012), 401–407, https://doi.org/10.1007/978-3-642-28332-1_34; read in arXiv:1108.2759v1 (titled "Cayley automatic groups are not Cayley biautomatic") (Theorem 2, with the results of Kharlampovich–Khoussainov–Miasnikov and Bogopolski–Martino–Ventura quoted in the introduction, of arXiv:1108.2759v1).
