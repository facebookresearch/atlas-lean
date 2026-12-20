# Conormal modules under a surjective ring map

Let $\pi:A\to B$ be a surjection of commutative rings with identity, with kernel $K$. Suppose $J\subseteq A$ and $I\subseteq B$ are ideals such that $\pi^{-1}(I)=K+J$. The induced $A$-linear map $J/J^2\to I/I^2$ sends the class of $x$ to the class of $\pi(x)$. Its kernel consists exactly of the classes of elements of $K\cap J$, namely the image of $K\cap J$ under $J\to J/J^2$.

## Idea

Every target class has a representative coming from the source ideal. To describe the ambiguity in a lift one must pass to classes in the conormal module: elements of the intersection may already be zero modulo the square of the source ideal.

## Statements

- [The kernel on conormal modules is the image of the intersection of ideals](kernel.md)
- [A surjective ring map induces a surjection on conormal modules of image ideals](surjectivity.md) — shows that every conormal class in the target lifts.

## Sources

- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/Ideal/Cotangent.lean`, lines 408–411 and 418–421, for the induced linear map and its kernel.
