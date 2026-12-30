# Translates meeting the fundamental chamber of the Davis complex

Let $(W,S)$ be a Coxeter system with $S$ finite. For $T\subseteq S$ write $W_T=\langle T\rangle$ and call $T$ spherical if $W_T$ is finite. In the Davis complex $\Sigma(W,S)$ identify the fundamental chamber $K$ with the set of points $[1,x]$ for $x\in K$. The action is $u\cdot[w,x]=[uw,x]$.

The elements carrying the chamber to a translate that meets it form the following finite set:

$$
\{u\in W:uK\cap K\ne\varnothing\}
=\bigcup_{\substack{T\subseteq S\\T\text{ spherical}}} W_T.
$$

Intersections on the boundary count. The union includes $W_{\varnothing}=\{1\}$, even if $S$ is empty.

## Depends on

- [Coxeter matrix, Coxeter group and Coxeter system](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/coxeter-system.md)
- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md), for the chamber, mirrors and quotient relation.
- [Group action](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

- [The powerset of a finite set is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/the-powerset-of-a-finite-set-is-finite/the-powerset-of-a-finite-set-is-finite.md), for the set of spherical types.
- [The union of two finite sets is finite](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md), applied successively to the special subgroups.

## Sources

- [Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, Chapter 5 (Section 5.1 for the action, its stabilizers and the strict fundamental domain, and Lemma 5.1.7 for properness), Chapter 7 (Theorem 7.2.4)](geometric-action-on-the-davis-complex.md#sources).
