# Graphical calculus for compact closed categories

**Theorem (Joyal–Street 1991; Kelly–Laplaza 1980; Selinger 2011).** String diagrams are sound and complete: an equation between morphism terms holds in all monoidal categories iff its diagrams are planar isotopic, in all symmetric monoidal categories iff they are isomorphic, and in all compact closed categories, such as finite-dimensional vector spaces, iff they are isomorphic with cups, caps and loops.

Setting. A **monoidal signature** $\Sigma$ consists of a set of object variables and a set of morphism variables $f$, each with a domain and a codomain that are finite words in the object variables. **Morphism terms** over $\Sigma$ are built from the morphism variables and identities by composition $\circ$ and tensor product $\otimes$ (with the unit $I$ and the coherence isomorphisms), together with the symmetries $\sigma_{A,B} : A \otimes B \to B \otimes A$ in the symmetric case and, in the compact closed case, duals $A^*$ with units $\eta_A : I \to A^* \otimes A$ and counits $\epsilon_A : A \otimes A^* \to I$ satisfying the two snake (zig-zag) equations. An **interpretation** of $\Sigma$ in a category of the relevant kind assigns objects to object variables and morphisms of the right types to morphism variables, and extends to all terms. An equation $s = t$ between terms of the same type **holds** in a class of categories if $s$ and $t$ have equal interpretations under every interpretation in every category of the class.

Each term $t$ has a **diagram**: wires labelled by object variables (oriented, in the compact closed case, to distinguish $A$ from $A^*$), boxes labelled by morphism variables with input and output wires in the order of their domain and codomain, and free wire ends in the order of the domain and codomain of $t$; composition stacks diagrams, tensor product places them side by side, symmetries cross wires, and $\eta$, $\epsilon$ are a cup and a cap. Two diagrams are **isomorphic** if there is a bijection of boxes and wires preserving all labels, orientations, incidences, the orders of the inputs and outputs of each box and the order of the free ends. In the planar case, diagrams are drawn progressively (wires monotone from bottom to top) in a plane strip.

1. (Monoidal categories, Joyal–Street; Selinger, §3.1.) An equation $s = t$ holds in all monoidal categories if and only if the diagrams of $s$ and $t$ are equivalent under planar isotopy, a deformation through progressive plane diagrams fixing the free ends.
2. (Symmetric monoidal categories, Joyal–Street; Selinger, §3.5.) An equation holds in all symmetric monoidal categories if and only if the diagrams of $s$ and $t$ are isomorphic; how wires cross in a drawing is irrelevant.
3. (Compact closed categories; Selinger, §4.8, extending Kelly–Laplaza's coherence theorem for the free compact closed category on a category.) An equation holds in all compact closed categories if and only if the diagrams of $s$ and $t$, now allowed to contain cups, caps and closed loops and components without free ends, are isomorphic. Here a closed loop on a wire $A$ is the trace $\epsilon_A \circ \sigma_{A^*, A} \circ \eta_A$, the dimension of $A$, an endomorphism of $I$.
4. (Vector spaces.) The category $\mathrm{FdVect}_k$ of finite-dimensional vector spaces over a field $k$, with $\otimes$, the dual space $V^*$, $\eta_V(1) = \sum_i e^i \otimes e_i$ for a basis $(e_i)$ with dual basis $(e^i)$, and $\epsilon_V(v \otimes \alpha) = \alpha(v)$, is compact closed, and a closed loop on $V$ evaluates to $\dim V \cdot 1_k$. Hence by part 3 isomorphic diagrams denote equal linear maps for every assignment of spaces and maps; this is the soundness of Penrose's diagrammatic tensor notation, in which contraction of [abstract indices](penrose-abstract-index-tensor-algebra.md) is joining of wires.

## Depends on

None.

## Proof depends on

None.

## Remarks

The "if" directions are soundness: isomorphic or isotopic diagrams represent equal morphisms in every model. The "only if" directions are completeness: the morphisms of the free monoidal, symmetric monoidal or compact closed category on $\Sigma$ are exactly the diagrams up to the stated equivalence. Penrose introduced the graphical notation for tensors, in which a vector space of negative dimension, as for the binor calculus of spin networks, corresponds to loops valued $-2$.

## Sources

- A. Joyal and R. Street, "The geometry of tensor calculus, I", *Advances in Mathematics* 88 (1991), 55–112. https://doi.org/10.1016/0001-8708(91)90003-P
- G. M. Kelly and M. L. Laplaza, "Coherence for compact closed categories", *Journal of Pure and Applied Algebra* 19 (1980), 193–213. https://doi.org/10.1016/0022-4049(80)90101-2
- P. Selinger, "A survey of graphical languages for monoidal categories", in B. Coecke (ed.), *New Structures for Physics*, Lecture Notes in Physics 813, Springer, 2011, pp. 289–355. https://doi.org/10.1007/978-3-642-12821-9_4, §3.1 (planar monoidal categories), §3.5 (symmetric monoidal categories) and §4.8 (compact closed categories)
- R. Penrose, "Applications of negative dimensional tensors", in D. J. A. Welsh (ed.), *Combinatorial Mathematics and its Applications*, Academic Press, 1971, pp. 221–244.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §12.8 (tensors; abstract-index and diagrammatic notation).
