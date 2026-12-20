# Partial L-functions of two weak lifts

Let $E/F$ be a cyclic extension of number fields of prime degree $\ell$ and let $\eta$ be an idele
class character of $F$ with kernel the norm subgroup from $E$. For $i=1,2$ let $n_i\ge 1$ and let
$\pi_i$ on $\mathrm{GL}_{n_i}(\mathbb A_F)$ and $\Pi_i$ on $\mathrm{GL}_{n_i}(\mathbb A_E)$ be
automorphic representations such that $\Pi_i$ is a weak base change lift of $\pi_i$.

**Lemma.** For all sufficiently large finite sets $S$ of places of $F$, writing $S_E$ for the
places above $S$, the partial Euler products satisfy

$$
L^{S_E}(s,\Pi_1\times\Pi_2)=
\prod_{j=1}^{\ell}L^S\bigl(s,\pi_1\times(\pi_2\otimes\eta^j)\bigr).
$$

Here $s$ is the complex variable, $\times$ denotes the Rankin–Selberg pair, and the twist acts by
the determinant. The products omit the indicated sets of places; the local factor for parameters
$A,B$ and residue cardinality $q$ is $\det(1-q^{-s}A\otimes B)^{-1}$.

## Depends on

- [Weak base change for GLₙ](weak-base-change.md), for the two lifting hypotheses
- [Global reciprocity law](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for $\eta$
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../rankin-selberg-l-functions-for-gl-n.md), for the partial Euler products

## Proof depends on

- [Primes in Galois extensions of prime degree split, are inert, or ramify totally](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/ramification-in-extensions-of-number-fields/ncard-primes-over-ramification-idx-inert.md), for the two unramified splitting types
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for the unramified parameters in the local computation
- [Global reciprocity law](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for the values of the unramified twists on uniformizers

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 3, §2, p. 200 (Euler factors),
  §4, p. 202 (setup), and Lemma 4.3, p. 204 (the computation is left to the reader).
