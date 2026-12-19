# Gorensteinness modulo a nonzerodivisor

Let $(A, \mathfrak m, \kappa)$ be a [Noetherian](../../noetherian-and-artinian-rings/noetherian-ring.md) [local ring](../local-rings-and-residue-fields/local-ring.md). Let $f \in \mathfrak m$
be a nonzerodivisor. Set $B = A/(f)$. Then $A$ is a
[Gorenstein local ring](gorenstein-local-ring.md) if and only if $B$ is a
[Gorenstein local ring](gorenstein-local-ring.md).

## Depends on

- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Gorenstein local ring](gorenstein-local-ring.md)

## Proof depends on

None.

## Expansion

- Prove that for a Noetherian local ring $(A, \mathfrak m, \kappa)$ with normalized dualizing complex $\omega_A^\bullet$ and a nonzerodivisor $f \in \mathfrak m$, there is a distinguished triangle $\omega_B^\bullet \to \omega_A^\bullet \to \omega_A^\bullet \to \omega_B^\bullet[1]$ in $D(A)$ with $\omega_B^\bullet$ a normalized dualizing complex for $B = A/(f)$ (The Stacks project authors, 2026, Tag 0A7T).
- Prove that a Noetherian local ring $(A, \mathfrak m, \kappa)$ is Gorenstein if and only if $\operatorname{Ext}^i_A(\kappa, A) = 0$ for $i \gg 0$ (The Stacks project authors, 2026, Tag 0BJI).
- Prove that for a ring map $A \to B$ the functor $R\operatorname{Hom}(B, -)$ is right adjoint to the restriction functor $D(B) \to D(A)$ (The Stacks project authors, 2026, Tag 0A70).
- Prove that for a surjective ring map $R \to A$ whose kernel $I$ is an invertible $R$-module, $R\operatorname{Hom}(A, -)$ is isomorphic to $K \mapsto K \otimes^{\mathbf L}_R N[-1]$, where $N$ is the inverse of the invertible $A$-module $I \otimes_R A$ (The Stacks project authors, 2026, Tag 0BZH).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.21 (Gorenstein rings), Lemma 47.21.7,
  <https://stacks.math.columbia.edu/tag/0BJJ>.
