# Local coefficient systems

A local system of abelian groups on $X$ is a functor
$\Pi_1(X)\to\mathbf{Ab}$, where the fundamental groupoid has points as
objects and homotopy classes of paths relative to their endpoints as arrows.
Transport along a path class from $x$ to $y$ is an isomorphism from the group
at $x$ to the group at $y$ whose forward map is the functor's map, and
transport along $p$ then $q$ is the composite of the two transports in that
order. On a path-connected space, for a basepoint $x$ the monodromy
equivalence between local systems and abelian groups with an action of
$\pi_1(X,x)$ sends a system to its fibre at $x$, each loop class acting by the
functor's map, and sends a morphism of systems to its component at $x$. The
constant system with fibre $A$ has fibre $A$ at every point and identity
transport.

## Expansion

Statement prerequisites:

- [The fundamental groupoid](../../homotopy-theory/fundamental-groupoid.md): the functor uses path classes and their composition, with loop classes giving the monodromy action.
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §3.H, “Local Coefficients,” the bundle/monodromy description.
