# Character table of a dihedral group with odd rotation order

Let $n=2m+1\ge3$. In $D_n$ of order $2n$, let $r$ be rotation through $2\pi/n$ and $s$ reflection across the $y$-axis, with the polygon centered at the origin and symmetric about that axis. The columns below are labeled by conjugacy class representatives; the middle column stands for one column for each $1\le j\le m$. The row $\lambda_\delta$ denotes the linear character with $\lambda_\delta(r)=1$ and $\lambda_\delta(s)=\delta$. The row $\chi_k$ corresponds to the two-dimensional representation whose rotation angle is $2\pi k/n$.

The irreducible complex characters of $D_n$ are exactly the following $m+2$ class functions, each listed once; the representatives $1$, $r^j$ ($1\le j\le m$) and $s$ meet each conjugacy class exactly once.

| Irreducible character | $1$ | $r^j$ | $s$ |
| --- | ---: | ---: | ---: |
| $\lambda_{1}$ | $1$ | $1$ | $1$ |
| $\lambda_{-1}$ | $1$ | $1$ | $-1$ |
| $\chi_k$, $1\le k\le m$ | $2$ | $2\cos(2\pi kj/n)$ | $0$ |

## Depends on

- [Dihedral group](../../group-basics/standard-families-of-groups/dihedral-groups/dihedral-group.md)
- [Conjugacy classes in a dihedral group with odd rotation order](conjugacy-classes-odd-rotation-order.md)
- [Conjugacy class](../burnside-s-p-a-q-b-theorem/conj-class.md)
- [One-dimensional complex representations of a dihedral group](one-dimensional-complex-representations.md)
- [Two-dimensional irreducible complex representations of a dihedral group](two-dimensional-complex-representations.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Isomorphism classes of simple representations](../burnside-s-p-a-q-b-theorem/irr.md)

## Proof depends on

- [Characters are class functions](../irreducible-characters-and-class-functions/character-is-class-function.md) — Grimus and Ludl use one representative per class (§3.3.2, Theorem 3.34(2), p. 18).
- [Character value at the identity](../burnside-s-p-a-q-b-theorem/char-fun-one.md) — Grimus and Ludl identify the identity column with the row dimensions (§3.3.3, p. 20).

## Sources

- W. Grimus and P. O. Ludl, [*Finite flavour groups of fermions*](https://arxiv.org/pdf/1110.6376v4), §5.3.2, equations (136)–(139), p. 36 (generators and order); Table 2, p. 38.
- L. Dai and Y. Li, [*Primitive decompositions of idempotents of the group algebras of dihedral groups and generalized quaternion groups*](https://www.aimspress.com/aimspress-data/math/2024/10/PDF/math-09-10-1365.pdf), *AIMS Mathematics* 9 (2024), §2.2, Table 1, p. 28153.
