# Synchronizability of eight 2×2 matrices is undecidable over semirings containing a free semigroup

Over any semiring whose multiplicative monoid contains a copy of the monoid of words over two letters, it is undecidable whether a given two-state deterministic weighted automaton over an eight-letter alphabet, equivalently a set of eight $2 \times 2$ matrices, is synchronizable.

**Theorem.** Let $\mathbb{K}$ be a semiring such that the semigroup $(\{a, b\}^*, \cdot)$ of words embeds into the multiplicative monoid $(K, \cdot, 1)$. Then $\mathbb{K}$-$\mathbf{Sync}$ is undecidable, already for two-state deterministic weighted automata over an alphabet of size $8$, that is, for sets of eight $2 \times 2$ matrices over $\mathbb{K}$ (in the sense of [synchronizing matrices over a semiring](synchronizing-matrices-over-a-semiring.md)). The instances are finite objects: identifying $\{a, b\}^*$ with its image in $K$, the matrices of the proof have entries in $\{0\} \cup \{a, b\}^+$, given as words, namely $A(u, v) = \left(\begin{smallmatrix} u & 0 \\ 0 & v \end{smallmatrix}\right)$ and $B(u, v) = \left(\begin{smallmatrix} u & 0 \\ v & 0 \end{smallmatrix}\right)$ built from an instance of the Post correspondence problem (Proposition 5 of the source).

An example is the semiring $(\mathcal{P}(\Sigma^*), \cup, \cdot, \emptyset, \{\varepsilon\})$ of languages over an alphabet with at least two letters: it is positive, so its location synchronization problem is in $\mathbf{PSPACE}$, while its synchronization problem is undecidable.

## Depends on

- [Synchronizing matrices over a semiring](synchronizing-matrices-over-a-semiring.md)
- [Semirings for weighted automata](../part-01/semirings-for-weighted-automata.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable for Claus instances of size 7](../../../../undecidable-problems/post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md)
- [The nonempty-words test is primitive recursive](../../../../undecidable-problems/post-correspondence-problem/primrec-nonempty-words-b.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion links the undecidability of this fixed-last-pair problem: given seven pairs of [nonempty words](../../../../undecidable-problems/post-correspondence-problem/nonempty-words.md) over $\{a,b\}$, is there a [PCP solution](../../../../undecidable-problems/post-correspondence-problem/is-solution.md) ending with pair $1$? The prefix may be empty and may use any of the seven pairs, with repetitions.

The [MPCP theorem](../../../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-mpcp.md) prescribes the first pair but does not bound the list length. The seven-pair Claus theorem allows empty images, and its restricted version prescribes both endpoints and excludes them from the interior.

Using the Claus bound requires a computable reduction to the fixed-last-pair problem above. The reduction from that problem to synchronizability must produce eight distinct matrices even for lists with repeated pairs.

## Sources

- S. Iván, "Synchronizing weighted automata", in Z. Ésik and Z. Fülöp (eds.), *Proceedings 14th International Conference on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, 2014, pp. 301–313, doi:[10.4204/EPTCS.151.21](https://doi.org/10.4204/EPTCS.151.21); numbering of arXiv:1403.5729v3: Proposition 5 with its proof, and the remark after it on the semiring of languages.
