# Gorensteinness along a flat local homomorphism

Let $A \to B$ be a flat local homomorphism of Noetherian local rings, and let
$\mathfrak m_A$ be the maximal ideal of $A$. Then $B$ is a
[Gorenstein local ring](gorenstein-local-ring.md) if and only if both $A$ and
$B/\mathfrak m_A B$ are [Gorenstein local rings](gorenstein-local-ring.md).

## Depends on

- [Gorenstein local ring](gorenstein-local-ring.md)

## Proof depends on

- Finite injective dimension of local Gorenstein rings, used in Stacks, Lemma 47.21.9.
- Characterization by eventual vanishing of residue-field Ext: Stacks, `lemma-gorenstein-ext`.
- Base change for Ext: More on Algebra, `lemma-pseudo-coherence-and-base-change-ext`.
- Derived Hom as a right adjoint to restriction: Stacks, `lemma-right-adjoint`.
- Faithful flatness of a flat local homomorphism, used in Stacks, Lemma 47.21.9.
- Residue-field Ext concentration: Stacks, `lemma-normalized-finite` and `lemma-apply-CM`.
- [A Gorenstein local ring is Cohen–Macaulay](gorenstein-cohen-macaulay.md) (Stacks, `lemma-gorenstein-CM`).
- The closed-fibre conclusion: Stacks, `lemma-normalized-finite`.

## Expansion

The proof uses finite injective dimension of local Gorenstein rings and faithful
flatness of a flat local homomorphism, together with Stacks,
`lemma-gorenstein-ext`, `lemma-right-adjoint`, `lemma-normalized-finite`, and
`lemma-apply-CM`, and More on Algebra, `lemma-pseudo-coherence-and-base-change-ext`.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.21 (Gorenstein rings), Lemma 47.21.9,
  <https://stacks.math.columbia.edu/tag/0DW6>.
