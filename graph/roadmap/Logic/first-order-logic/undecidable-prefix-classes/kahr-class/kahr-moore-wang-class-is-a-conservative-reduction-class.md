# The Kahr–Moore–Wang class is a conservative reduction class

Every first-order formula can be translated, computably, into a ∀∃∀ sentence over binary relation symbols only, preserving satisfiability and finite satisfiability.

**Theorem (Kahr, Moore and Wang; Gurevich and Koryakov).** The [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall\exists\forall, (0, \omega), (0)]$ is a [conservative reduction class](conservative-reduction-classes.md): there is a function, computed on codes by a multi-stack machine, that sends each first-order formula $\psi$, with equality and function symbols allowed, to a sentence $\forall x\, \exists u\, \forall y\, \varphi$, with $\varphi$ quantifier-free and built from binary relation symbols only, without equality, constants and other function symbols, that is satisfiable if and only if $\psi$ is satisfiable and finitely satisfiable if and only if $\psi$ is finitely satisfiable.

The page assumes the coding of formulas of [Conservative reductions](conservative-reductions.md).

## Remarks

Börger, Grädel and Gurevich state the theorem as Theorem 3.1.9 (p. 91), crediting it to Kahr, Moore and Wang and to Gurevich and Koryakov. The page adds the coding of formulas.

## Depends on

- [Conservative reduction classes](conservative-reduction-classes.md)
- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)

## Proof depends on

- [Quadrant tiling reduces to satisfiability in the Kahr–Moore–Wang class](quadrant-tiling-reduces-to-the-kahr-moore-wang-class.md)

## Expansion

The source's proof (pp. 91–92) applies its Corollary 3.1.8 (p. 91), by which a class $X$ of formulas is a conservative reduction class as soon as some computable map $\mathcal D \mapsto \psi_{\mathcal D} \in X$ on domino systems yields a finitely satisfiable formula whenever $\mathcal D$ tiles $\mathbb N \times \mathbb N$ periodically and an unsatisfiable one whenever $\mathcal D$ has no tiling of $\mathbb N \times \mathbb N$. It takes for $\psi_{\mathcal D}$ the [∀∃∀ reduction sentence](reduction-sentence-of-a-tiling-instance.md), and the linked reduction page gives the second condition. A good expansion adds pages for periodic tilings of $\mathbb N \times \mathbb N$ (Definition 3.1.5, p. 90); for the first condition, which the source obtains by reading a periodic tiling, with periods $h$ horizontally and $v$ vertically, on $\mathbb Z_t \times \mathbb Z_t$ for $t = \operatorname{lcm}(h, v)$, with successor taken modulo $t$ (p. 92), the tilings of a square torus being defined on [Domino systems on square tori](../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md); and for Corollary 3.1.8. The source proves Corollary 3.1.8 (p. 91) by chaining three results: the reduction, taken from its proof of Trakhtenbrot's theorem (Theorem 2.1.30, p. 34), of the finitely satisfiable and of the unsatisfiable formulas to two halting problems $H_1$ and $H_2$; the reduction, taken from its proof of Theorem 3.1.7 in Appendix A (Berger; Gurevich and Koryakov; p. 90), of $H_1$ to domino systems with a periodic tiling and of $H_2$ to domino systems with no tiling of $\mathbb N \times \mathbb N$, two sets of domino systems that are [recursively inseparable](../../../model-theory/undecidable-theories/recursively-inseparable.md); and Gurevich's theorem that a recursive class to which all first-order formulas reduce semi-conservatively, that is, with unsatisfiable formulas sent to unsatisfiable ones and finitely satisfiable ones to finitely satisfiable ones, is a conservative reduction class (Definition 2.1.38 and Theorem 2.1.39, p. 37).

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 2.1, Theorem 2.1.30 (p. 34), Definition 2.1.38 and Theorem 2.1.39 (p. 37); Section 3.1.1, Definition 3.1.5 and Theorem 3.1.7 (p. 90) and Corollary 3.1.8 with its proof (p. 91); Section 3.1.2, Theorem 3.1.9 and its proof (pp. 91–92).
- A. S. Kahr, E. F. Moore and H. Wang, "Entscheidungsproblem reduced to the ∀∃∀ case", *Proceedings of the National Academy of Sciences of the USA* 48(3):365–377, 1962, doi:[10.1073/pnas.48.3.365](https://doi.org/10.1073/pnas.48.3.365) (the reduction class property for satisfiability; cited beside the copy read for [The Kahr–Moore–Wang class is undecidable](kahr-moore-wang-class-is-undecidable.md)).
