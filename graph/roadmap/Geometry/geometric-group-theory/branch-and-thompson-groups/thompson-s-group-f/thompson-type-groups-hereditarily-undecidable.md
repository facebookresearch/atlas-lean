# Groups of piecewise affine permutations meeting the continuous ones in a group F(r, Λ, A) with Λ ≠ {1} have hereditarily undecidable theory

The elementary theory of every Thompson group $F$, $T$, $V$, every Higman group $G_{n,r}$, and every group of piecewise affine permutations of an interval that meets the continuous ones in a group $F(r, \Lambda, A)$ with $\Lambda \ne \{1\}$, is hereditarily undecidable.

Let $r > 0$ be real, $\Lambda \ne \{1\}$ a subgroup of the multiplicative group of positive reals, and $A$ an additive subgroup of $\mathbb{R}$ containing $r$ and invariant under multiplication by $\Lambda$. Let $V(r, \Lambda, A)$ be the group of bijections $x\colon [0, r) \to [0, r)$ that are piecewise affine with finitely many cuts and singularities, right-continuous, with slopes in $\Lambda$, and with all cut and singular points and their images in $A$; let $F(r, \Lambda, A)$ be its subgroup of elements continuous in the usual topology. If $G$ is a subgroup of $V(r, \mathbb{R}^*_+, \mathbb{R})$ with $G \cap F(r, \mathbb{R}^*_+, \mathbb{R}) = F(r, \Lambda, A)$, then the elementary theory of $G$, in the pure-group signature with a single binary function symbol for the group operation, is hereditarily undecidable: every subtheory in the same signature is undecidable (Theorem C of the source).

The groups $F$, $T$, $V$ of Thompson are $F(1, \langle 2 \rangle, \mathbb{Z}[1/2])$, $T(1, \langle 2 \rangle, \mathbb{Z}[1/2])$, $V(1, \langle 2 \rangle, \mathbb{Z}[1/2])$, and Higman's groups are $G_{n,r} \cong V(r, \langle n \rangle, \mathbb{Z}[1/n])$, so all of them satisfy the hypothesis. For $F$, Bardakov and Tolstykh had shown that $F$ interprets the arithmetic.

## Depends on


- [Thompson's group $F$ by its standard presentation](thompson-f.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Complete theory of a first-order structure](../../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Hereditarily Undecidable](../../../../Logic/model-theory/undecidable-theories/hereditarily-undecidable.md)

## Proof depends on


- [The restricted wreath product of two infinite cyclic groups interprets arithmetic](integer-wreath-product-interprets-arithmetic.md)
- [A finitely axiomatized essentially undecidable subtheory forces hereditary undecidability](finite-axioms-hereditary-undecidability.md)
- [Interpretations with parameters transfer hereditary undecidability](hereditary-undecidability-transfer.md)

## Expansion

Theorem A composes the interpretation of $(\mathbb N,+,\times)$ in the restricted wreath product $\mathbb Z\wr\mathbb Z$ (Lemma 5.1) with a copy of that group definable with parameters in each eligible $G$. The interpretation in the wreath product is linked; the construction of the copy (Lemma 4.4) and the proof of its definability in $G$ (Proposition 4.5) remain separate prerequisites.

For Theorem C, the linked finite-axiom criterion (Lemma 2.13) and transfer along interpretations with parameters (Lemma 6.2) account for the deductions in Proposition 6.4. The remaining arithmetic input is the existence of a finitely axiomatized essentially undecidable subtheory of the complete theory of $(\mathbb N,+,\times)$. Altınel and Muranov state it as Theorem 6.3 and refer to the proof in Mostowski, Robinson, and Tarski, Theorem 9.

Theorem B is a separate parameter-free result for $F(r,\Lambda,A)$ when $\Lambda$ is nontrivial cyclic. Its remaining prerequisites are the centralizer descriptions and the definability of the domain, equality, and arithmetic operations in the endpoint-slope interpretation of Proposition 5.2.

## Sources

- T. Altınel and A. Muranov, "Interprétation de l'arithmétique dans certains groupes de permutations affines par morceaux d'un intervalle", Journal of the Institute of Mathematics of Jussieu 8 (2009), no. 4, 623–652, https://doi.org/10.1017/S1474748009000024; read in arXiv:0807.1079v2 (English version, "Interpretation of the arithmetic in certain groups of piecewise affine permutations of an interval") (Theorems A, B and C in the introduction, proved in the sections "Interpretations of the arithmetic" and "Undecidability" of arXiv:0807.1079v2).
