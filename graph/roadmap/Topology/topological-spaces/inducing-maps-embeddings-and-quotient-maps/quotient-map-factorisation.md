# Factoring continuous maps through a quotient map

Let $X,Y,Z$ be topological spaces and $q\colon X\to Y$ a quotient map.
Composition with $q$ gives a bijection from the continuous maps $Y\to Z$ to
the continuous maps $g\colon X\to Z$ that are constant on each fibre of $q$.
In other words, if $g$ is continuous and $q(x)=q(x')$ implies $g(x)=g(x')$
for all $x,x'\in X$, then there is a unique continuous map $h\colon Y\to Z$
with $h\circ q=g$.

## Sources

- Mathlib, [`Topology.IsQuotientMap.liftEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Basic.lean#L505-L514).
