# Left-invariant derivation

Let $\mathbb{k}$ be a nontrivially normed field, $I$ a model with corners on a normed space $E$ over $\mathbb{k}$ with model space $H$, and $G$ a monoid with a topology and an atlas of charts to $H$ that is a $C^\infty$ manifold modelled on $I$ with $C^\infty$ multiplication $G\times G\to G$. Let $C^\infty(G)$ be the $\mathbb{k}$-algebra of $C^\infty$ functions $G\to\mathbb{k}$, with $\mathbb{k}$ modelled on itself, and for $g\in G$ let $L_g:G\to G$, $h\mapsto gh$, be left multiplication by $g$.

A left-invariant derivation of $G$ is a map $X:C^\infty(G)\to C^\infty(G)$ such that:

1. $X$ is a $\mathbb{k}$-linear derivation: it is $\mathbb{k}$-linear and $X(fh)=f\,X(h)+h\,X(f)$ for all $f,h\in C^\infty(G)$;
2. $X$ is left-invariant: for every $g\in G$ and every $f\in C^\infty(G)$, $X(f\circ L_g)(1)=(Xf)(g)$.

Condition 2 says that the point derivation $f\mapsto (Xf)(1)$ at the identity, pushed forward by the differential of $L_g$, is the point derivation $f\mapsto (Xf)(g)$ at $g$.

## Sources

- Mathlib, [`LeftInvariantDerivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/LeftInvariantDerivation.lean#L46 "LeftInvariantDerivation").
