# Reduced homology of a wedge sum: for pointed spaces whose basepoints are closed and are deformation retracts of neighbourhoods, the inclusions induce an isomorphism $\bigoplus_\alpha \tilde H_n(X_\alpha) \cong \tilde H_n(\bigvee_\alpha X_\alpha)$

Let $(X_\alpha, x_\alpha)_{\alpha \in I}$ be a family of pointed topological spaces such that each $(X_\alpha, \{x_\alpha\})$ is a good pair. Let $\bigvee_\alpha X_\alpha$ be their wedge sum, with inclusions $i_\alpha\colon X_\alpha \to \bigvee_\beta X_\beta$. Then for every $n$, the homomorphism $\Phi\colon \bigoplus_\alpha \tilde H_n(X_\alpha) \to \tilde H_n(\bigvee_\alpha X_\alpha)$ given by $(c_\alpha)_\alpha \mapsto \sum_\alpha (i_\alpha)_* c_\alpha$ on integral reduced singular homology is an isomorphism.

## Proof sketch

Each $\{x_\alpha\}$ is closed in $X_\alpha$ and has a neighborhood that deformation retracts onto it. Taking the disjoint union of these neighborhoods makes $(\bigsqcup X_\alpha, \bigsqcup \{x_\alpha\})$ a good pair, whose quotient is $\bigvee X_\alpha$. The quotient isomorphism for good pairs gives $H_n(\bigsqcup X_\alpha, \bigsqcup\{x_\alpha\}) \cong \tilde H_n(\bigvee X_\alpha)$. Relative singular homology of a disjoint union is the direct sum, and $H_n(X_\alpha, x_\alpha) \cong \tilde H_n(X_\alpha)$ by the reduced long exact sequence, since a point is contractible. By naturality of these sequences the composite is $\Phi$. Finally, $r_\alpha i_\beta$ is the identity for $\beta = \alpha$ and constant otherwise, and a constant map factors through a contractible point. So $(r_\alpha)_*\Phi$ is the $\alpha$-th projection, which identifies $\Phi^{-1}$.

## Expansion

- The wedge of a family of pointed spaces, its basepoint and the inclusions of the summands.
- The empty family: the isomorphism for the empty direct sum and the one-point wedge.
- Additivity of integral singular homology for disjoint unions of spaces and of pairs, with the maps induced by the inclusions.

## Depends on

- [Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$](good-pair.md)
- [Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex](reduced-homology.md)
- [The external direct sum](../../../../Algebra/graded-structures/the-external-direct-sum/statement.md), for the domain of $\Phi$.
- [Inclusion of a summand in an external direct sum](../../../../Algebra/graded-structures/the-external-direct-sum/inclusion-of-a-summand.md), for the maps $\iota_\alpha$ from the individual homology groups into that domain.

## Proof depends on

- [Evaluation of an induced additive map on a summand](../../../../Algebra/graded-structures/the-external-direct-sum/induced-map-on-a-summand.md), for the identity $\Phi(\iota_\alpha(c))=(i_\alpha)_*c$ on each summand.
- [A contractible space has trivial reduced singular homology](contractible-reduced-homology-vanishes.md)
- [The homology of a good pair is the reduced homology of its quotient](good-pair-quotient-homology.md)
- [Naturality of the long exact sequence of a pair in singular homology: a map of pairs $f\colon (X, A) \to (Y, B)$ induces a commutative ladder between the long exact sequences, so the connecting homomorphisms satisfy $\partial \circ f_* = (f|_A)_* \circ \partial$](homology-long-exact-sequence-pair-naturality.md)
- [Long exact sequence of reduced homology of a pair: for a nonempty subspace $A$ of $X$, $\cdots \to \tilde H_n(A) \to \tilde H_n(X) \to H_n(X, A) \to \tilde H_{n-1}(A) \to \cdots$ is exact](../../../not-yet-classified/reduced-pair-sequence/reduced-singular-homology-pair-exact.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
