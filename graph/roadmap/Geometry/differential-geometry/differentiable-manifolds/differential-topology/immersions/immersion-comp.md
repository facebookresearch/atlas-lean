# Composition of immersions

Let $\mathbb{K}$ be a nontrivially normed field, let
$n \in \mathbb{N} \cup \{\infty, \omega\}$, and let $M$, $N$, $N'$ be charted spaces
modeled on normed spaces over $\mathbb{K}$ with boundaryless target models $J$, $J'$. If $f : M \to N$ and $g : N \to N'$ are
$C^n$ immersions, then $g \circ f$ is a $C^n$ immersion.

Here a map is a $C^n$ immersion when there is a normed space $F$ over $\mathbb{K}$ such that
around every point, in suitable charts around the point and its image, the map reads
$u \mapsto \varphi(u, 0)$ for some continuous linear isomorphism $\varphi : E \times F \to E'$,
where $E$ and $E'$ are the model spaces of the source and target.

Proof: Apply the pointwise composition construction using the product of the two global
complements, then package the resulting fixed-complement immersion.

## Sources

- J. Lee, Introduction to Smooth Manifolds, 2nd ed., Ch. 4.
