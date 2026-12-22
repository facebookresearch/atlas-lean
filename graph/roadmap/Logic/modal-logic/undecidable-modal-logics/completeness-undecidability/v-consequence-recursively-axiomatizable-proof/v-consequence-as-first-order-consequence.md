# Consequence over completely additive BAOs as first-order semantic consequence

Fix a finite modal signature $I$, its [first-order correspondence language](bao-first-order-language.md) $L_I$, and the finite [first-order theory of $\mathcal V$-BAOs](v-bao-first-order-theory.md) $T_{\mathcal V}(I)$. For every set $\Sigma$ of modal formulas and every modal formula $\varphi$ in signature $I$,

$$
\Sigma \models_{\mathcal V} \varphi \iff T_{\mathcal V}(I) \cup \{\tau(\sigma) : \sigma \in \Sigma\} \models \tau(\varphi),
$$

where $\Sigma \models_{\mathcal V} \varphi$ means that every [$\mathcal V$-BAO](../completely-additive-bao.md) for signature $I$ that [validates](../bao-validity.md) every member of $\Sigma$ also validates $\varphi$, $\tau$ is the [translation to universally closed equations](equational-translation-of-modal-formulas.md), and $\models$ on the right-hand side is first-order semantic consequence over all nonempty $L_I$-structures.

## Depends on

- [Normal polymodal logic](../normal-polymodal-logic.md)
- [Modal validity in a Boolean algebra with operators](../bao-validity.md)
- [Completely additive Boolean algebra with operators](../completely-additive-bao.md)
- [First-order correspondence language for Boolean algebras with operators](bao-first-order-language.md)
- [First-order axiom system for completely additive BAOs](v-bao-first-order-theory.md)
- [Translation of modal formulas to universally closed BAO equations](equational-translation-of-modal-formulas.md)

## Proof depends on

- [Complete additivity of modal operators is first-order definable](../v-bao-first-order.md)
- [Modal validity in a BAO as satisfaction of a universally closed equation](modal-validity-as-first-order-equation.md)

## Sources

- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259> (not read; unverified). Locators are to the authors' copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>: §3, p. 11 (consequence over a class of BAOs); Remark 3.4, p. 13 (polymodal convention); §4, Corollary 4.5, p. 17 ($\mathcal V = \mathcal R$); and §6.3, p. 28, Corollary 6.8 and the paragraph following it.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer (1981), <https://doi.org/10.1007/978-1-4613-8130-3> (not read; unverified). Locators are to the authors' Millennium Edition (2012 update), ISBN 978-0-9880552-0-9, <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf>: Chapter I, §1, Definition 1.4 and constructions (A)–(B), pp. 6–7 (equivalence of equational and order-theoretic lattices); Chapter I, §3, Theorem 3.2, p. 10 (equivalence of the two distributive laws); Chapter IV, §1, Definition 1.1, pp. 116–117 (equational characterization of Boolean algebras); and Chapter V, §1, Definition 1.10, p. 195 (first-order semantic consequence).
