# A complete intersection local ring is Gorenstein

Every [complete intersection local ring](complete-intersection-local-ring.md) is a
[Gorenstein local ring](gorenstein-local-ring.md).

## Proof sketch

The completion $\widehat A$ is $R/(f_1, \ldots, f_r)$ with $R$ regular local and
$f_1, \ldots, f_r$ an $R$-regular sequence. A regular local ring is Gorenstein, and for a
nonzerodivisor $f$ in the maximal ideal of a Noetherian local ring $B$, the ring $B$ is
Gorenstein if and only if $B/(f)$ is; applying this $r$ times shows $\widehat A$ is Gorenstein.
Finally $A \to \widehat A$ is a flat local homomorphism whose closed fibre
$\widehat A/\mathfrak m \widehat A$ is the residue field, and for a flat local homomorphism
$A \to B$ of Noetherian local rings $B$ is Gorenstein exactly when $A$ and $B/\mathfrak m_A B$
are; so $A$ is Gorenstein.

## Expansion

The proof of [Gorensteinness modulo a nonzerodivisor](gorenstein-modulo-nonzerodivisor.md)
uses Stacks, `lemma-divide-by-nonzerodivisor`, `lemma-gorenstein-ext`,
`lemma-right-adjoint`, and `lemma-compute-for-effective-Cartier-algebraic`.
The proof of [Gorensteinness along a flat local homomorphism](gorenstein-flat-local-homomorphism.md)
uses finite injective dimension of local Gorenstein rings and faithful flatness,
together with Stacks, `lemma-gorenstein-ext`, `lemma-right-adjoint`,
`lemma-normalized-finite`, and `lemma-apply-CM`, and More on Algebra,
`lemma-pseudo-coherence-and-base-change-ext`.

## Depends on

- [Complete intersection local ring](complete-intersection-local-ring.md)
- [Gorenstein local ring](gorenstein-local-ring.md)

## Proof depends on

- [A regular local ring is Gorenstein](../regular-local-rings/regular-local-gorenstein.md)
- [Completion of a Noetherian local ring is faithfully flat](../adic-completion/kernels-of-evaluation-maps-out-of-adic-completio/faithfully-flat-adic-completion-maximal.md)
- [Gorensteinness modulo a nonzerodivisor](gorenstein-modulo-nonzerodivisor.md)
- [Gorensteinness along a flat local homomorphism](gorenstein-flat-local-homomorphism.md)

## Sources

- J. Jeffries, *Math 615: Local Cohomology*, lecture notes, University of Michigan, Winter 2018, Section 4.3 (Worksheet on Gorenstein rings), exercise 2, <https://jack-jeffries.github.io/UM/LCnotes.pdf>.
- For the proof: the Stacks Project, version a04446e (28 July 2026), Section 47.21 (Gorenstein rings), Lemmas 47.21.3, 47.21.7 and 47.21.9,
  <https://stacks.math.columbia.edu/tag/0DW6>.
- The Stacks Project, version a04446e (28 July 2026), Section 23.8 (Local complete intersection rings), Definition 23.8.5,
  <https://stacks.math.columbia.edu/tag/09PY>.
