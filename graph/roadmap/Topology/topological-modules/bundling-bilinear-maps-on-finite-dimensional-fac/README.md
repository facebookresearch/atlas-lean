# Bundling bilinear maps on finite-dimensional factors as continuous maps

Let $k$ be a complete nontrivially normed field and let $E,F,G$ be topological vector spaces over $k$, with continuous addition, negation and scalar multiplication. Suppose $E$ and $F$ are finite dimensional and Hausdorff. A bilinear map $b:E\times F\to G$ defines a continuous linear map from $E$ to the space of continuous linear maps $F\to G$ with its topology of bounded convergence. The map sends $x$ to $y\mapsto b(x,y)$. No corresponding finiteness or separation assumption is required of $G$.

## Idea

Fixing the first input leaves a linear map on a finite-dimensional Hausdorff space, so that map is continuous. The first input also varies linearly into the operator space; finite dimensionality of its domain supplies continuity a second time.

## Statements

- [From bilinear maps to iterated continuous linear maps (`LinearMap.toContinuousBilinearMap`)](from-bilinear-maps-to-iterated-continuous-linear.md)
