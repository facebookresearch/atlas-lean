# The existence of an n-tiling with an initial and a final tile is undecidable

An instance is a tuple $\mathcal T = \langle T, t_0, t_F, H, V \rangle$, where the set $T$ of tiles is finite, $t_0 \in T$ is the initial tile, $t_F \in T$ is the final tile, and $H, V \subseteq T \times T$ are the horizontal and vertical compatibility relations, such that some *padding tile* $\square \in T$ satisfies $(t, \square) \in H \cap V$ for every $t \in T$. For an integer $n \ge 1$, an *$n$-tiling* of $\mathcal T$ is a function $f \colon \mathbb N \times \{1, \dots, n\} \to T$, where $\mathbb N = \{0, 1, \dots\}$, such that

- $f(0, 1) = t_0$;
- $f(i_F, j_F) = t_F$ for some $i_F \in \mathbb N$ and $j_F \in \{1, \dots, n\}$;
- $(f(i, j), f(i, j + 1)) \in H$ for all $i \in \mathbb N$ and $j \in \{1, \dots, n - 1\}$;
- $(f(i, j), f(i + 1, j)) \in V$ for all $i \in \mathbb N$ and $j \in \{1, \dots, n\}$.

**Theorem (Lewis and Papadimitriou).** It is [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether a given instance $\mathcal T$ has an $n$-tiling for some $n \ge 1$.

## Remarks

The source's claims beyond the statement above.

- The padding tile may be assumed without loss of generality (proof of Lemma 3.3, p. 33:7). The source states this without proof.
- The problem is informally equivalent to halting for Turing machines whose tape is infinite in one direction (proof of Lemma 3.3, p. 33:7). The source states this without proof.

## Expansion

The source gives no proof: it cites the textbook of Lewis and Papadimitriou for the theorem, and its proof is in no text read here.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Dependencies not recorded.

## Sources

- A. Finkel and E. Lozes, "Synchronizability of communicating finite state machines is not decidable", *Logical Methods in Computer Science* 19(4), article 33, 2023, <https://doi.org/10.46298/lmcs-19(4:33)2023>; read in arXiv:1702.07213v7, <https://arxiv.org/abs/1702.07213v7>, the journal version, whose pages are used: Section 3.1, proof of Lemma 3.3, p. 33:7.
- H. R. Lewis and C. H. Papadimitriou, *Elements of the Theory of Computation*, 2nd edition, Prentice Hall, 1998, cited by Finkel and Lozes for the theorem, p. 33:7 and p. 33:28 (not read; unverified).
