# Iván's claim that synchronizability of weighted automata over ℕ is undecidable

S. Iván claims that no algorithm decides, given finitely many square matrices over the natural numbers, whether some nonempty product of them has exactly one nonzero column with all entries of that column equal, and that the same holds over every semiring in which $1$ has infinite additive order. The proof given there is incomplete (see the Expansion).

**Claim.** Iván (arXiv:1403.5729v3, Theorem 2) claims that the problem $\mathbb{N}$-$\mathbf{Sync}$, which asks, given $n > 0$ and a finite set $\mathcal{M}$ of $n \times n$ matrices over the semiring $(\mathbb{N}, +, \cdot, 0, 1)$, whether $\mathcal{M}$ is [synchronizable](synchronizing-matrices-over-a-semiring.md), is undecidable, and consequently that, if $\mathbb{N}$ embeds into a semiring $\mathbb{K}$, that is, if $1$ has infinite order in $(K, +, 0)$, then $\mathbb{K}$-$\mathbf{Sync}$ is undecidable. The proof given there is incomplete (see the Expansion).

By contrast, location synchronizability over $\mathbb{N}$ is in $\mathbf{PSPACE}$, because $\mathbb{N}$ is a positive semiring. Over $\mathbb{Z}$ both synchronizability problems are undecidable, by a reduction from the mortality problem for integer matrices (Proposition 6 of the source).

## Depends on

- [Synchronizing matrices over a semiring](synchronizing-matrices-over-a-semiring.md)
- [Semirings for weighted automata](../part-01/semirings-for-weighted-automata.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A synchronizable set of the six-by-six matrices has a synchronizing product beginning with B and ending with C](synchronizing-products-through-b-and-c.md)
- [The column of a product through B that ends with C](column-of-a-product-through-b-ending-in-c.md)
- [MPCP is undecidable](../../../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-mpcp.md)
- [The unary code of an injective indexing is uniquely decodable](../../../../undecidable-problems/post-correspondence-problem/unary-hom-injective.md)
- [The nonempty-words test is primitive recursive](../../../../undecidable-problems/post-correspondence-problem/primrec-nonempty-words-b.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [The six-by-six correspondence matrices are computable in polynomial time](six-by-six-correspondence-matrices-are-computable.md)

## Expansion

The source reduces the Post correspondence problem over $\{0, 1\}$ with a fixed first pair to $\mathbb{N}$-$\mathbf{Sync}$, sending a list $P$ of pairs $(u_i, v_i)$ of nonempty words to its [six-by-six matrices](six-by-six-matrices-of-a-fixed-first-pair-instance.md) $\mathcal{M}_P$. If $\mathcal{M}_P$ is synchronizable, some product $B A_{i_2} \cdots A_{i_t} C$ is [synchronizing](synchronizing-products-through-b-and-c.md), and the [first column](column-of-a-product-through-b-ending-in-c.md) of such a product is $(a, a, a, a, b, b)$ with $a = \mathrm{int}(u_1 u_{i_2} \cdots u_{i_t})$ and $b = \mathrm{int}(v_1 v_{i_2} \cdots v_{i_t})$. The source's last step, that this column is constant and nonzero exactly when $u_1 u_{i_2} \cdots u_{i_t} = v_1 v_{i_2} \cdots v_{i_t}$, fails for its digits $0$ and $1$, for which $\mathrm{int}(01) = \mathrm{int}(1) = 1$ and $\mathrm{int}(0) = 0$: the one-pair instance $(01, 1)$ has no solution, yet $BC$ is synchronizing; the one-pair instance $(0, 0)$ has a solution, yet every product $B A_{i_2} \cdots A_{i_t} C$ has first column zero, so $\mathcal{M}_P$ is not synchronizable. A good expansion adds:

- a settled correction of that step, for example by first applying to every word an injective morphism whose images begin with $1$, such as $0 \mapsto 10$ and $1 \mapsto 11$, so that $\mathrm{int}$ is injective and positive on the words that occur;
- a page for the transfer of solutions of the [modified Post correspondence problem](../../../../undecidable-problems/post-correspondence-problem/mpcp.md), and of nonempty words, along an injective word homomorphism, which the [unary code](../../../../undecidable-problems/post-correspondence-problem/unary-hom-injective.md) needs to bring [MPCP is undecidable](../../../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-mpcp.md) to the binary alphabet;
- a page for the computability of the reduction, for a fixed encoding of the instances with the matrix entries written in binary (see [The six-by-six correspondence matrices are computable in polynomial time](six-by-six-correspondence-matrices-are-computable.md));
- for the clause on $\mathbb{K}$, a page for the transfer of synchronizability along the injective map $n \mapsto n \cdot 1$ from $\mathbb{N}$ to $\mathbb{K}$.

## Sources

- S. Iván, "Synchronizing weighted automata", in Z. Ésik and Z. Fülöp (eds.), *Proceedings 14th International Conference on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, 2014, pp. 301–313, doi:[10.4204/EPTCS.151.21](https://doi.org/10.4204/EPTCS.151.21); numbering of arXiv:1403.5729v3: Theorem 2 with its proof, Proposition 4 (location synchronizability over positive semirings) and Proposition 6 with the remark after it (reduction from mortality).
