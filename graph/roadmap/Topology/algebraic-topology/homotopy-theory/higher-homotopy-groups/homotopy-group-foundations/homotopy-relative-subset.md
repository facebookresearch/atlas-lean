# Homotopy relative to a subset

Let $X$ and $Y$ be [topological spaces](../../../../topological-spaces/topological-space.md), let $A \subseteq X$ be a subset, and let $f_0, f_1 \colon X \to Y$ be [continuous maps](../../../../topological-spaces/continuous-map.md) agreeing on $A$. A *homotopy relative to $A$* from $f_0$ to $f_1$ is a [homotopy](../../homotopy.md) $H \colon X \times [0,1] \to Y$ with $H(x, 0) = f_0(x)$ and $H(x, 1) = f_1(x)$ for every $x \in X$, such that $H(a, t) = f_0(a)$ for every $a \in A$ and every $t \in [0,1]$; when such a homotopy exists we write $f_0 \simeq f_1 \text{ rel } A$. When $A = \emptyset$, this reduces to an unrestricted homotopy between $f_0$ and $f_1$; when $A = X$, a homotopy relative to $A$ exists if and only if $f_0 = f_1$.

## Depends on

- [Topological space](../../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../topological-spaces/continuous-map.md)
- [Homotopy of continuous maps](../../homotopy.md)

## Proof depends on

None.

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, p. 3 (<https://pi.math.cornell.edu/~hatcher/AT/ATch0.pdf>), and Section 4.1, p. 340 (<https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf>).
