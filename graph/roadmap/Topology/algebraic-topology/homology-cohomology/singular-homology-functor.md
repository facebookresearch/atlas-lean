# Singular homology functor

Let $\mathcal A$ be a preadditive category with coproducts indexed by sets in the universe of the spaces and with homology for complexes. For $n\geq 0$, the $n$-th singular homology functor sends a coefficient object $A\in\mathcal A$ and a topological space $X$ to $H_n(C_*(X;A))$, the $n$-th homology object of its [singular chain complex](singular-chain-complex-functor.md). The construction is functorial in both $A$ and $X$: it defines a functor $\mathcal A\to(\mathbf{Top}\to\mathcal A)$.

## Following a cycle through a map

Take ordinary, unreduced homology with integer coefficients. An $n$-chain is a finite integer sum of continuous maps $\sigma\colon\Delta^n\to X$ from the standard $n$-simplex. A chain $z$ represents a class $[z]$ in $H_n(X;\mathbb Z)$ precisely when it is a **cycle**: $\partial z=0$. Two cycles $z$ and $z'$ represent the same class precisely when $z'-z=\partial b$ for some $(n+1)$-chain $b$.

For a continuous map $f\colon X\to Y$, replace each $\sigma$ in a chain by $f\circ\sigma$, keeping its coefficient. Call the resulting chain $f_\#z$. Restricting $f\circ\sigma$ to a face gives $f$ composed with the restriction of $\sigma$ to that face, so $\partial(f_\#z)=f_\#(\partial z)$. Thus a cycle goes to a cycle, and adding $\partial b$ to $z$ adds only $\partial(f_\#b)$ to its image. This is why $f_*[z]=[f_\#z]$ does not depend on the choice of cycle.

## Expansion

Derived here, not stated by the cited sources: for example, each point is a $0$-cycle. A path $p$ from $x$ to $y$, viewed as a singular $1$-simplex, has boundary $y-x$. Hence $[x]=[y]$ in $H_0(X;\mathbb Z)$. The path $f\circ p$ has boundary $f(y)-f(x)$: whether we use $x$ or $y$ to represent that class, we get the same class in $H_0(Y;\mathbb Z)$.

## Reference for cycle representatives

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf), ENS, 2009–2010, §5.1, [pp. 103–104](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=103) (cycles modulo boundaries, and the map a chain map induces); §5.2, [pp. 110–114](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=110) (singular chains, the induced map, and the path calculation in the proof of Proposition 5.6).
