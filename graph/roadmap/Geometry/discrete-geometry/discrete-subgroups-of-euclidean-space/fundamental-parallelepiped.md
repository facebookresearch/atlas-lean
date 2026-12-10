# Fundamental parallelepiped of a basis

Let $K$ be a normed field with a linear order (such as $\mathbb{R}$), let $E$ be a normed vector
space over $K$, and let $b = (b_i)_{i \in \iota}$ be a basis of $E$ over $K$, indexed by any set
$\iota$. Write $x_i(m) \in K$ for the $i$-th coordinate of $m \in E$ in the basis $b$, so that
$m = \sum_i x_i(m)\, b_i$ with only finitely many nonzero terms. The *fundamental parallelepiped*
of $b$ (Mathlib's fundamental domain of the $\mathbb{Z}$-span of $b$) is the set of vectors all of
whose coordinates lie in the half-open interval $[0, 1)$:

$$P(b) = \{\, m \in E : 0 \le x_i(m) < 1 \text{ for every } i \in \iota \,\}.$$

For a finite basis this is $\{\sum_i t_i b_i : t_i \in [0, 1)\}$. When moreover $K$ is an ordered
field with a floor function, such as $\mathbb{R}$, its translates by the integer combinations of the
$b_i$ tile $E$
([Unique translate into the fundamental parallelepiped](unique-translate-into-fundamental-parallelepiped.md)).

## Sources

- O. Regev, *Lattices in Computer Science*, Tel Aviv University, Fall 2004, Lecture 1
  ("Introduction"), Definition 3 (fundamental parallelepiped of a lattice basis in
  $\mathbb{R}^m$).
