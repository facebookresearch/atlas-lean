# Cuspidal twists from equality of Satake powers

Let $E/F$ be a cyclic extension of number fields, not necessarily of prime degree. Let $n\ge 1$
and let $\pi,\pi'$ be **unitary cuspidal** automorphic representations of $\mathrm{GL}_n(\mathbb A_F)$,
where $\mathbb A_K$ is the adele ring of $K$. At a finite place $v$ unramified in $E$ write
$f_v$ for the residue degree of a place $w$ above $v$. When both local components are unramified,
let $t_{\pi,v},t_{\pi',v}$ denote their Satake parameters, taken up to conjugacy.

**Theorem.** Suppose that at almost every finite place $v$,

$$
t_{\pi,v}^{f_v}=t_{\pi',v}^{f_v}.
$$

Then $\pi'\simeq\pi\otimes(\chi\circ\det)$ for some character $\chi$ of
$\mathbb A_F^\times/(F^\times N_{E/F}(\mathbb A_E^\times))$, with $N_{E/F}$ the idele norm.
The hypothesis compares data over $F$; it does not require the existence of a lift over $E$.

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](../../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for the two cuspidal representations
- [Tensor product theorem for automorphic representations](../../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for their local components at $v$
- [Completion preserves the inertia degree](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/inertia-deg-adic-completion-integers-map.md), for the residue degree $f_v$ at $w\mid v$
- [Unramified Satake parameters and local Langlands L-factors for split reductive groups](../../../reductive-groups-over-local-fields/reductive-structure-and-satake-theory/unramified-satake-isomorphism-and-parameters.md), item 2 for the two semisimple conjugacy classes
- [Global reciprocity law](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for the idele norm quotient

## Proof depends on

- [Global reciprocity law](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/reciprocity-law/global-reciprocity-law.md), for the class field character and the Frobenius image of an unramified uniformizer
- [The Frobenius element generates the decomposition group at an unramified prime](../../../../RingTheory/ramification/frobenius-elements/frobenius-elements-and-complete-splitting/arith-frob-at-generates-stabilizer-of-is.md), for the Frobenius generator at $w\mid v$
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../rankin-selberg-l-functions-for-gl-n.md), for the pole at $1$ and nonvanishing away from poles on $\operatorname{Re}s=1$ for unitary cuspidal pairs

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 3, (1.1), p. 199, (2.1)–(2.3),
  p. 200, and Theorem 3.1 and proof, p. 201; also Chapter 1, §6.3, p. 54. This page states only the
  unitary cuspidal case of Theorem 3.1, the scope of the Rankin–Selberg input used here.
