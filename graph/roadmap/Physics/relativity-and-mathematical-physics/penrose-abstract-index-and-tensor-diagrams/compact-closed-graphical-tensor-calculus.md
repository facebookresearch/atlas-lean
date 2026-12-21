# Graphical calculus for compact closed categories

**Theorem (Selinger, §§3.1, 3.5, 4.8).** String diagrams are sound and complete for monoidal categories (planar isotopy, Theorem 3.1), symmetric monoidal categories (diagram isomorphism, Theorem 3.12), and—for simple signatures—compact closed categories such as finite-dimensional vector spaces (cups, caps, and loops; Theorem 4.33 and Caveat 4.34).

Setting. A **monoidal signature** $\Sigma$ consists of a set of object variables and a set of morphism variables $f$, each with a domain and a codomain that are finite words in the object variables. **Morphism terms** over $\Sigma$ are built from the morphism variables and identities by composition $\circ$ and tensor product $\otimes$ (with the unit $I$ and the coherence isomorphisms), together with the symmetries $\sigma_{A,B} : A \otimes B \to B \otimes A$ in the symmetric case and, in the compact closed case, duals $A^*$ with units $\eta_A : I \to A^* \otimes A$ and counits $\epsilon_A : A \otimes A^* \to I$ satisfying the two snake (zig-zag) equations. An **interpretation** of $\Sigma$ in a category of the relevant kind assigns objects to object variables and morphisms of the right types to morphism variables, and extends to all terms. An equation $s = t$ between terms of the same type **holds** in a class of categories if $s$ and $t$ have equal interpretations under every interpretation in every category of the class.

Each term $t$ has a **diagram**: wires labelled by object variables (oriented, in the compact closed case, to distinguish $A$ from $A^*$), boxes labelled by morphism variables with input and output wires in the order of their domain and codomain, and free wire ends in the order of the domain and codomain of $t$; composition stacks diagrams, tensor product places them side by side, symmetries cross wires, and $\eta$, $\epsilon$ are a cup and a cap. Two diagrams are **isomorphic** if there is a bijection of boxes and wires preserving all labels, orientations, incidences, the orders of the inputs and outputs of each box and the order of the free ends. In the planar case, diagrams are drawn progressively (wires monotone from bottom to top) in a plane strip.

1. (Monoidal categories; Selinger, §3.1, Theorem 3.1, crediting Joyal and Street.) An equation $s = t$ holds in all monoidal categories if and only if the diagrams of $s$ and $t$ are equivalent under planar isotopy, a deformation through progressive plane diagrams fixing the free ends.
2. (Symmetric monoidal categories; Selinger, §3.5, Theorem 3.12, crediting Joyal and Street.) An equation holds in all symmetric monoidal categories if and only if the diagrams of $s$ and $t$ are isomorphic; how wires cross in a drawing is irrelevant.
3. (Compact closed categories on simple signatures; Selinger, §4.8, Theorem 4.33 and Caveat 4.34, crediting Kelly and Laplaza, Theorem 8.2.) When $\Sigma$ is a simple signature (each morphism variable has a single object variable as domain and a single object variable as codomain, i.e., a free compact closed category on a category), an equation holds in all compact closed categories if and only if the diagrams of $s$ and $t$, now allowed to contain cups, caps and closed loops and components without free ends, are isomorphic. Here a closed loop on a wire $A$ is the trace $\epsilon_A \circ \sigma_{A^*, A} \circ \eta_A$, the dimension of $A$, an endomorphism of $I$. Selinger (Caveat 4.34) notes that while Theorem 4.33 is stated for general monoidal signatures, no published proof is known beyond simple signatures.
4. (Vector spaces.) The category $\mathrm{FdVect}_k$ of finite-dimensional vector spaces over a field $k$, with $\otimes$, the dual space $V^*$, $\eta_V(1) = \sum_i e^i \otimes e_i$ for a basis $(e_i)$ with dual basis $(e^i)$, and $\epsilon_V(v \otimes \alpha) = \alpha(v)$, is compact closed, and a closed loop on $V$ evaluates to $\dim V \cdot 1_k$. Isomorphic diagrams denote equal linear maps for every assignment of spaces and maps, matching Penrose's diagrammatic notation for [abstract indices](penrose-abstract-index-tensor-algebra.md) (Penrose, §12.8 (not read; unverified)).

## Depends on

- [Penrose abstract-index tensor algebra](penrose-abstract-index-tensor-algebra.md)

## Proof depends on

- [Penrose abstract-index tensor algebra](penrose-abstract-index-tensor-algebra.md)

## Remarks

The "if" directions are soundness: isomorphic or isotopic diagrams represent equal morphisms in every model. The "only if" directions are completeness: the morphisms of the free monoidal, symmetric monoidal, or (on simple signatures) compact closed category on $\Sigma$ are the diagrams up to the stated equivalence. Penrose (§12.8 (not read; unverified)) introduced diagrammatic notation for tensors, including negative-dimension loops valued $-2$ in the binor calculus.

## Sources

- P. Selinger, "A survey of graphical languages for monoidal categories", in B. Coecke (ed.), *New Structures for Physics*, Lecture Notes in Physics 813, Springer, 2011 ([arXiv:0908.3347v1](https://arxiv.org/abs/0908.3347v1)), §3.1 (Theorem 3.1), §3.5 (Theorem 3.12), and §4.8 (Theorem 4.33 and Caveat 4.34).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §12.8 (not read; unverified).
