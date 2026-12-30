# ω-like sequences in Euclidean space are copies of the naturals

Let $n\ge 1$ be an integer, let $T\subseteq\mathbb R^n$ carry the restriction of Euclidean betweenness, and let $P$ be an ω-like sequence in $T$ with zero-point $z$ and successor relation $E$. Write $\mathbb N=\{0,1,2,\ldots\}$ and let $\mathrm{succ}=\{(i,i+1):i\in\mathbb N\}$.

There is an injective map $h\colon\mathbb N\to P$ with $h(0)=z$ such that, for all $i,j\in\mathbb N$,

$$
(i,j)\in\mathrm{succ}\quad\Longleftrightarrow\quad(h(i),h(j))\in E.
$$

If $T=\mathbb R^n$, this map is surjective and hence is an isomorphism of the two relational structures.

## Depends on

- [ω-like sequences and their successor relation](omega-like-sequences-and-their-successor-relation.md)

## Proof depends on

- [A zero-point is the unique base point](zero-point-is-the-unique-base-point.md)
- [Every point of an ω-like sequence has a unique successor](omega-like-sequences-have-unique-successors.md)

## Remarks

Orient the containing line so that $z$ is the least point of $P$; all other points lie on one side of $z$ by the zero-point condition. Iterating the unique successor from $z$ gives a strictly increasing map $h$. Uniqueness of each successor ensures that $h$ also reflects the successor relation.

If some $t\in P$ is omitted, then $t$ is above every $h(i)$: it is above $h(0)=z$ and cannot equal the next iterate or lie strictly between consecutive iterates. In the real coordinate on the oriented line, let $s$ be the least upper bound of the iterates. No iterate equals $s$. If $s\in P$, discrete spacing from $s$ toward $z$ gives an interval immediately below $s$ with no points of $P$, contradicting the least-upper-bound property. If $s\notin P$ and $T=\mathbb R^n$, then $s\in T$ and lies strictly between $z$ and $t$. The ω-like condition puts $s$ between two points of $P$ with no point of $P$ strictly between them. An iterate lies strictly between the lower of those two points and $s$, again a contradiction.

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, “Undecidable First-Order Theories of Affine Geometries,” *Logical Methods in Computer Science* 9(4:26), 2013, <https://arxiv.org/pdf/1310.8200v3>, §4.1, Definition 4.6 (p. 12) and Lemma 4.7 and its proof (pp. 12–13).
