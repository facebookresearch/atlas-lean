# A lattice is distributive exactly when it has no sublattice $M_3$ or $N_5$

Let $M_3$ be
the five-element lattice $\{0, a, b, c, 1\}$ in which $a$, $b$, $c$ are pairwise incomparable, with
$x \wedge y = 0$ and $x \vee y = 1$ for any two distinct $x, y \in \{a, b, c\}$, and let $N_5$ be
the five-element lattice $\{0, a, b, c, 1\}$ with $0 < a < b < 1$ and $0 < c < 1$, where $c$ is
incomparable to $a$ and to $b$, and $a \wedge c = b \wedge c = 0$ and $a \vee c = b \vee c = 1$.
A lattice $K$ embeds into a lattice $L$ when some injective map $K \to L$ preserves binary joins and
meets; such an image is a sublattice of $L$ isomorphic to $K$. For every lattice $L$:

1. $x \wedge (y \vee z) \ne (x \wedge y) \vee (x \wedge z)$ for some $x, y, z \in L$ if and only if
   $M_3$ or $N_5$ embeds into $L$;
2. $x \vee (y \wedge z) \ne (x \vee y) \wedge (x \vee z)$ for some $x, y, z \in L$ if and only if
   $M_3$ or $N_5$ embeds into $L$;
3. $L$ is not modular, that is, $(x \vee y) \wedge z \not\le x \vee (y \wedge z)$ for some
   $x, y, z \in L$ with $x \le z$, if and only if $N_5$ embeds into $L$.

## Sources

- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition, online version of 2000 (the authors' pre-2012 PDF), Chapter I. In §2, Definitions 2.1, 2.4 and 2.5 (pp. 10–11) describe isomorphisms, sublattices and embeddings. In §3, Definition 3.1 and Theorem 3.2 (p. 12) give the two equivalent distributive laws. Definition 3.3 and the discussion following it (p. 13) give the modular law $x \le y \Rightarrow x \vee (y \wedge z) = y \wedge (x \vee z)$ and its inequality form. Figure 5 (p. 13) labels the diamond $M_5$ rather than $M_3$. For nonempty lattices (§1, Definition 1.1, p. 5), Theorem 3.6 (Birkhoff, pp. 14–16) gives items 1 and 2, and Theorem 3.5 (Dedekind, p. 14) gives item 3. The Lean theorem also covers the empty lattice. <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra.pdf>
- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer-Verlag, 1981, Chapter I, §3, Theorems 3.5 and 3.6 (not read; unverified).
