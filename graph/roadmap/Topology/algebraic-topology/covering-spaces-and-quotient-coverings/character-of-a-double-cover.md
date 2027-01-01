# The character of a double cover

A *double cover* of a topological space $X$ is a covering map $p:E\to X$ whose fibres all have exactly two points. Let $x\in X$. For a loop $\gamma$ at $x$ and a point $e\in p^{-1}(x)$ let $\gamma\cdot e$ be the endpoint of the lift of $\gamma$ that starts at $e$. Then $e\mapsto\gamma\cdot e$ is a permutation of the two-point set $p^{-1}(x)$, and it depends only on the class of $\gamma$ in $\pi_1(X,x)$.

The *character* of $p$ at $x$ is the homomorphism $\phi_p:\pi_1(X,x)\to\mathbb Z/2$ with $\phi_p([\gamma])=0$ if both lifts of $\gamma$ are closed, and $\phi_p([\gamma])=1$ if they exchange the two points over $x$.

For a loop $\gamma$ at another point $y$ that is joined to $x$ by a path $\beta$, let $\phi_p(\gamma)$ be the value of $\phi_p$ at the class of the loop that follows $\beta$, then $\gamma$, then $\beta$ backwards. This does not depend on $\beta$, it is $0$ if both lifts of $\gamma$ are closed and $1$ if neither is, and it does not change if $\gamma$ is run backwards.

## Depends on

- [Fundamental group at a base point](../fundamental-group/fundamental-group.md)
- [Recognizing a path lift](../homotopy-theory/homotopy-lifting-for-covering-spaces/recognizing-a-path-lift.md), for covering maps and the lift of a path with a given starting point

## Proof depends on

- [Lifting a concatenation of paths](../homotopy-theory/homotopy-lifting-for-covering-spaces/lifting-a-concatenation-of-paths.md)
- [Monodromy orbits correspond to path components of a cover](../../not-yet-classified/monodromy-components/orbit-equiv-zeroth-homotopy.md), for the action of $\pi_1(X,x)$ on the fibre

## Expansion

- Source check: compare with the action of the fundamental group on the fibre in Hatcher, §1.3.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, pp. 67–71, for the correspondence between covers and actions on a fibre. The formulation for two sheets is made here.
