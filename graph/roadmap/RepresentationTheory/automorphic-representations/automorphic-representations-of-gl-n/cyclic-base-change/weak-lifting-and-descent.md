# Weak lifting and descent in prime degree

Let $E/F$ be a cyclic extension of number fields of prime degree $\ell$. Fix a generator $\sigma$ of
$\mathrm{Gal}(E/F)$ and a character $\eta$ of the ideles of $F$ with kernel
$F^\times N_{E/F}(\mathbb A_E^\times)$. Twisting by $\eta$ means twisting through the determinant.
Write $\Pi^\sigma=\Pi\circ\sigma$, with $\sigma$ acting on entries, and call $\Pi$ stable if
$\Pi^\sigma\simeq\Pi$. All representations below are automorphic and induced from unitary cuspidal
data. Products $\times$ mean normalized parabolic induction from the indicated blocks. A lift means a
[weak base change lift](weak-base-change.md).

**Theorem.** For $n\ge 1$, write $\pi$ for representations of $\mathrm{GL}_n(\mathbb A_F)$ and
$\Pi$ for representations of $\mathrm{GL}_n(\mathbb A_E)$, up to isomorphism.

- (a) A cuspidal $\pi$ with $\pi\not\simeq\pi\otimes\eta$ has a unique stable lift, which is cuspidal.
- (b) If $\pi$ is cuspidal and $\pi\simeq\pi\otimes\eta$, then $n=\ell m$ and there is a cuspidal
  $\rho$ of $\mathrm{GL}_m(\mathbb A_E)$ with $\rho^\sigma\not\simeq\rho$ such that the only lift of
  $\pi$ is $\rho\times\rho^\sigma\times\cdots\times\rho^{\sigma^{\ell-1}}$.
- (c) Every $\pi$ in the indicated class has exactly one lift in that class.
- (d) A stable cuspidal $\Pi$ lifts a cuspidal $\pi$. Any two such descents differ by a twist by
  a power of $\eta$, and none is isomorphic to its twist by $\eta$.
- (e) If $n=\ell m$ and $\rho$ is any cuspidal representation of $\mathrm{GL}_m(\mathbb A_E)$ with
  $\rho^\sigma\not\simeq\rho$, the product in (b) is stable and lifts a unique cuspidal $\pi$.
  This $\pi$ satisfies $\pi\simeq\pi\otimes\eta$.
- (f) Every stable $\Pi$ in the class lifts at least one $\pi$ in the class.

## Expansion

Separate the isolation of Hecke characters in the discrete trace identity (p. 204) from the pole
comparisons using Lemma 4.3 (pp. 204–207). For (e), include the count of Levi subgroups and the
comparison of intertwining operators under permutation of the blocks, (4.3)–(4.5), pp. 207–210.

## Depends on

- [Weak base change for GLₙ](weak-base-change.md), for the almost-everywhere lifting condition
- [Automorphic representations induced from unitary cuspidal data](induced-from-cuspidal.md), for the class on both sides and the block products
- [Global reciprocity law](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for $\eta$

## Proof depends on

- [Discrete trace comparison for cyclic base change](discrete-trace-comparison.md), for the identity (4.1)–(4.2) used in both directions
- [Cuspidal twists from equality of Satake powers](cuspidal-twists.md), for the twists that contribute to the same Hecke character after base change
- [Partial L-functions of two weak lifts](partial-l-functions.md), for the product over the twists in Lemma 4.3
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../rankin-selberg-l-functions-for-gl-n.md), for (2.1)–(2.3) and the comparison of pole orders at $1$
- [Jacquet–Shalika classification of automorphic representations of GLₙ](../jacquet-shalika-classification.md), for (2.4), identifying the inducing data
- [Eisenstein series and their meromorphic continuation](../../automorphic-forms-on-reductive-groups/eisenstein-series.md), for the cuspidal support and intertwining operators

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 3, Definition 1.1, p. 199,
  (2.1)–(2.4), p. 200, Definition 4.1 and Theorem 4.2(a)–(f), pp. 202–203, proof, pp. 203–210.
