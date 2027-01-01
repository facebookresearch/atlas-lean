# Every point of an ω-like sequence has a unique successor

Let $n\ge 1$ be an integer, let $T\subseteq\mathbb R^n$ carry the restriction of Euclidean betweenness, and let $P$ be an ω-like sequence in $T$ with successor relation $E$. For every $u\in P$, there is exactly one $v\in P$ such that $(u,v)\in E$.

## Depends on

- [ω-like sequences and their successor relation](omega-like-sequences-and-their-successor-relation.md)

## Proof depends on

- [A zero-point is the unique base point](zero-point-is-the-unique-base-point.md)

## Remarks

Let $z$ be the zero-point. The base-point condition ensures that $P$ has at least two points, and the zero-point condition places all points other than $z$ on one side of $z$. Write $<$ for the order on the containing line oriented so that $z$ is the least point of $P$. Then $E$ relates a point to its immediate neighbor in the increasing direction.

Fix $u\in P$. Since $z$ is a base point, there is a point $v\in P$ with $u<v$. Discrete spacing gives a point $w\in T$ with $u<w\le v$ and no point of $P$ strictly between $u$ and $w$. If $w\in P$, it is a successor of $u$. Otherwise $u<w<v$, and the ω-like condition gives points $a,b\in P$ with $a<w<b$ and no point of $P$ strictly between $a$ and $b$. The choice of $w$ rules out $u<a<w$. If $a<u$, then $u$ lies strictly between $a$ and $b$, also impossible. Hence $a=u$, so $b$ is a successor of $u$. Two distinct successors are impossible because the nearer one would lie strictly between $u$ and the farther one.

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, “Undecidable First-Order Theories of Affine Geometries,” *Logical Methods in Computer Science* 9(4:26), 2013, <https://arxiv.org/pdf/1310.8200v3>, §4.1, Definitions 4.1–4.4 (p. 11), Definition 4.6 and the first paragraph of the proof of Lemma 4.7 (p. 12).
