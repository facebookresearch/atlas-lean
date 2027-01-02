# Charts of a principal bundle correspond to sections

Let $p:P\to B$ be a [principal $G$-bundle](principal-bundle-classes.md) for a topological group $G$.

1. The action of $G$ on $P$ is free, and each nonempty fibre of $p$ is one orbit. For $x,y\in P$ with $p(x)=p(y)$ let $\delta(x,y)\in G$ be the element with $x\,\delta(x,y)=y$. The map $\delta:\{(x,y)\in P\times P:p(x)=p(y)\}\to G$ is continuous.
2. Let $U\subseteq B$ be open. For a continuous section $s:U\to P$ of $p$ the map

    $$
    U\times G\to p^{-1}(U),\qquad(b,g)\mapsto s(b)g
    $$

    is an equivariant homeomorphism over $U$, with the inverse $x\mapsto(p(x),\delta(s(p(x)),x))$. Every equivariant homeomorphism $U\times G\to p^{-1}(U)$ over $U$ arises in this way from exactly one continuous section.

So $P$ is isomorphic to $B\times G$ over $B$ if and only if $p$ has a continuous section on $B$. As $p$ is locally a projection of a product with a nonempty factor, it is surjective.

## Depends on

- [Principal bundles and associated bundles](principal-bundle-classes.md)

## Proof depends on

None.

## Expansion

Compare the statement with the account of trivial principal bundles in the cited notes.

## Sources

- Stephen A. Mitchell, [*Notes on principal bundles and classifying spaces*](https://sites.math.washington.edu/~mitchell/Notes/prin.pdf), University of Washington, June 2011, §2, pp. 2–3: background.

The statement in this form and its proof are derived here.
