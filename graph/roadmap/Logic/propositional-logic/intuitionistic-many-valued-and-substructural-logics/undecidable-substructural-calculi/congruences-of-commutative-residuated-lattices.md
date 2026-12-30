# Principal congruences of commutative residuated lattices

In a commutative residuated lattice, the congruence that identifies a negative element $b$ with $1$ relates two elements exactly when some power of $b$ lies below both residuals between them.

Let $\mathbf{A}$ be a commutative residuated lattice, as on [simple and spineless equations](simple-and-spineless-equations-over.md), and let $b \in A$ with $b \leq 1$. Let $\theta$ be the least congruence of $\mathbf{A}$ containing the pair $(b, 1)$. Then for all $x, y \in A$,

$$(x, y) \in \theta \iff b^k \leq (x \to y) \wedge (y \to x) \ \text{ for some } k \in \mathbb{N},$$

with $b^0 = 1$.

In particular, for $z \leq 1$, $(z, 1) \in \theta$ if and only if $b^k \leq z$ for some $k \in \mathbb{N}$.

## Depends on

- [Simple and spineless equations over commutative residuated lattices](simple-and-spineless-equations-over.md), for commutative residuated lattices

## Proof depends on

- [The powers of a negative element define a congruence of a commutative residuated lattice](the-powers-of-a-negative-element-define-a-congruence.md), so that $\theta$ is contained in the relation on the right
- [A congruence that identifies a negative element with 1 contains the relation of its powers](congruences-identifying-a-negative-element-with-one.md), for the other inclusion

## Expansion

The two inclusions have pages, listed above, so this route does not need the general correspondence between congruences and convex submonoids of the negative cone. It remains to check the statement against a source for that correspondence, of which this is the principal case; Galatos and St. John use the correspondence in the proof of their Lemma 5.6 and take it from the book credited below.

## Sources

The definitions are those of [simple and spineless equations](simple-and-spineless-equations-over.md). The main result is derived here.

- N. Galatos, P. Jipsen, T. Kowalski and H. Ono, *Residuated Lattices: An Algebraic Glimpse at Substructural Logics*, Studies in Logic and the Foundations of Mathematics 151, Elsevier, 2007, Theorem 3.47 (not read; unverified), for the general correspondence only.
- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46, the proof of Lemma 5.6 and footnote 9, p. 17, numbering of arXiv:2005.00645v1 (not read; unverified), for the use of the correspondence only.
