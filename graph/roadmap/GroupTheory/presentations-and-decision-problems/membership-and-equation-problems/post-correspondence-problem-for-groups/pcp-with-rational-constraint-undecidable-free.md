# The Post correspondence problem with a rational constraint is undecidable for free groups

There is a rational subset $\mathcal{R}$ of a free group such that no algorithm decides, for homomorphisms $g, h$ between free groups, whether some non-trivial $x \in \mathcal{R}$ satisfies $g(x) = h(x)$.

For finite alphabets $\Sigma$ and $\Delta$, homomorphisms $g, h\colon F(\Sigma) \to F(\Delta)$ and a rational subset $\mathcal{R} \subseteq F(\Sigma)$ (the image of a regular language over $\Sigma^{\pm 1}$), the Post correspondence problem with rational constraint asks whether there is $x \in \mathcal{R}$ with $x \ne 1$ and $g(x) = h(x)$. There exists a rational constraint $\mathcal{R}$ such that this problem, with input $g$ and $h$, is undecidable (Theorem B of the source).

The source leaves open whether the unconstrained Post correspondence problem for free groups is decidable.

## Depends on

- [Rational subset membership problem](../submonoid-and-rational-subset-membership/rational-subset-membership-problem.md)
- [Group](../../../group-basics/group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The generalized Post correspondence problem is undecidable in every group containing a non-abelian free subgroup](gpcp-undecidable-groups-with-free-subgroups.md)
- [Two noninjective homomorphisms from a free group have a nontrivial common kernel](free-group-common-kernel-nontrivial.md)
- [Marker homomorphisms for a generalized Post correspondence instance](extreme-letter-encoding-maps.md)
- [The marker construction preserves and reflects injectivity](extreme-letter-encoding-injectivity.md)
- [Agreement on a word with end markers encodes the equation with constants](extreme-letter-encoding-equation.md)

## Expansion

The proof requires an undecidability reduction from the word problem of a fixed finitely presented group to generalized Post correspondence on fixed finite alphabets, with neither homomorphism injective and with a nonidentity witness required. Lemma 2 invokes Myasnikov, Nikolaev and Ushakov for the reduction's equivalence. As displayed in Lemma 2, the letters $(d,1)$ for the presentation generators $d$ already allow $g(y)=w^{-1}$ and $h(y)=1$ for every nonidentity input word $w$, so those assignments do not establish the equivalence.

The marker maps encode the constants in the end letters $B,E$ and preserve the injectivity status of each map. Agreement on $ByE$ is equivalent to the equation with constants for that middle word $y$. Since the markers are fresh, $ByE$ is nonidentity even for $y=1$. If the middle word is the identity and both original maps are noninjective, the common-kernel lemma supplies a nonidentity middle word with the same two images.

The fixed-constraint conclusion also requires verifying that $BF(\Sigma)E$ is the image of a regular language over the enlarged alphabet and using that same set for every input to the constrained problem.

## Sources

- L. Ciobanu and A. D. Logan, "Variations on the Post correspondence problem for free groups", Developments in Language Theory (DLT 2021), Lecture Notes in Computer Science 12811 (2021), 90–102, https://doi.org/10.1007/978-3-030-81508-0_8; read in arXiv:2104.05772v1 (Theorem B in the introduction, restated as Theorem 3 in Section 4, and Lemma 2 in Section 2, of arXiv:2104.05772v1; the llncs class numbers lemmas and theorems separately).
