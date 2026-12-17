# Ehrhart reciprocity for a convex lattice polygon

Let $P$ be a closed convex polygon in $\mathbb R^2$ with nonempty interior and
vertices in $\mathbb Z^2$. Let $E_P$ be its Ehrhart polynomial, the polynomial
whose value at each nonnegative integer $m$ counts the lattice points in
$mP=\{mx:x\in P\}$. For every positive integer $n$, evaluating that polynomial
at $-n$ counts the lattice points strictly inside the *positive* dilate:

$$
E_P(-n)=|\operatorname{int}(nP)\cap\mathbb Z^2|.
$$

Source: Matthias Beck and Sinai Robins, *Computing the Continuous Discretely*,
2nd ed. (19 June 2020), [§2.6, Theorem 2.9(a–b), pp. 42–43](https://matthbeck.github.io/papers/ccd.pdf#page=58),
for the count on positive integer dilates and reciprocity; [§3.4, p. 69](https://matthbeck.github.io/papers/ccd.pdf#page=85),
for the interpretation of the constant term as counting the origin in the height-zero slice.

## Depends on

- [Polynomial counting the lattice points of dilates](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/ehrhart-counts.md)
- [Number of interior lattice points](interior-pts.md)

## Proof depends on

- [Ehrhart polynomial of a convex lattice polygon](polygon-ehrhart-polynomial.md)
- [Boundary lattice points under dilation](boundary-count-under-dilation.md)
