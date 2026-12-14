# Gorensteinness modulo a nonzerodivisor

Let $(A, \mathfrak m, \kappa)$ be a Noetherian local ring. Let $f \in \mathfrak m$
be a nonzerodivisor. Set $B = A/(f)$. Then $A$ is a
[Gorenstein local ring](gorenstein-local-ring.md) if and only if $B$ is a
[Gorenstein local ring](gorenstein-local-ring.md).

## Depends on

- [Gorenstein local ring](gorenstein-local-ring.md)

## Proof depends on

- Passage to a quotient by a nonzerodivisor: Stacks, `lemma-divide-by-nonzerodivisor`.
- Characterization by eventual vanishing of residue-field Ext: Stacks, `lemma-gorenstein-ext`.
- Derived Hom as a right adjoint to restriction: Stacks, `lemma-right-adjoint`.
- The derived Hom computation for an effective Cartier quotient: Stacks, `lemma-compute-for-effective-Cartier-algebraic`.

## Expansion

The forward implication uses Stacks, `lemma-divide-by-nonzerodivisor`.
The converse uses Stacks, `lemma-gorenstein-ext`, `lemma-right-adjoint`, and
`lemma-compute-for-effective-Cartier-algebraic`.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.21 (Gorenstein rings), Lemma 47.21.7,
  <https://stacks.math.columbia.edu/tag/0DW6>.
