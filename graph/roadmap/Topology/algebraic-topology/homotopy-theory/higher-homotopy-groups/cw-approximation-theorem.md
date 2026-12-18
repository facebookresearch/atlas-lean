# CW approximation: for every space X there are a CW complex Z and a weak homotopy equivalence Z → X

For every topological space $X$ there exist a CW complex $Z$ and a continuous map $f\colon Z \to X$ that is a weak homotopy equivalence.

## Proof sketch

Build $Z = \bigcup_n Z_n$ and $f_n = f|_{Z_n}$ without choices. $Z_0$ has a $0$-cell at each point of $X$. $Z_1$ adds a $1$-cell for each path in $X$, attached at its endpoints and mapped along the path. For $n \ge 1$, $Z_{n+1}$ adds two kinds of $(n+1)$-cells. One is attached along $\varphi\colon S^n \to Z_n$ and mapped by $H$, for each pair with $H\colon D^{n+1} \to X$ extending $f_n\varphi$. The other has constant attaching map at $x$, for each based map $(S^{n+1}, *) \to (X, x)$. A CW pair with relative cells of dimension $> n$ is $n$-connected. With the long exact sequence of homotopy groups of $(Z_{n+1}, Z_n)$, induction shows $f_{n+1}$ bijective on $\pi_k$ for $k \le n$ and surjective on $\pi_{n+1}$. This holds at $0$-cells, hence everywhere by change of basepoint. Compact subsets of CW complexes lie in finite subcomplexes, so this passes to $f$.

## Expansion

A good expansion of this node links each result it uses: Weak homotopy equivalence: a map f: X → Y inducing isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for all n ≥ 0 and all basepoints x_0; Every compact subset of a CW complex meets only finitely many cells, and hence lies in a finite subcomplex; A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected; Change of basepoint: a path γ from x_0 to x_1 induces an isomorphism π_n(X, x_1) → π_n(X, x_0) that depends only on the homotopy class of γ rel endpoints.

## Depends on

- [CW complexes](../cw-complex.md)
- [Weak homotopy equivalence: a map f: X → Y inducing isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for all n ≥ 0 and all basepoints x_0](weak-homotopy-equivalence.md)

## Proof depends on

- [Long exact sequence of homotopy groups of a pair](homotopy-les-pair.md)
- [A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected](cw-pair-high-cells-connected.md)
- [Change-of-basepoint isomorphism](../../../not-yet-classified/basepoint-change/change-basepoint-mul-equiv.md)
- [Compact subsets of CW complexes lie in finite subcomplexes](cw-compact-subset-finite-subcomplex.md)
- [Inductive cell-attaching step for CW approximation](cw-approximation-cell-attaching-step.md)
- [Attaching $k$-cells preserves lower-degree injectivity and surjectivity on homotopy groups](cw-cell-attaching-preserves-low-homotopy.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
