# Translation of modal formulas to universally closed BAO equations

Fix a finite modal signature $I$, the modal language of [normal polymodal logic](../normal-polymodal-logic.md) on propositional variables $p_0, p_1, \dots$, and the [first-order correspondence language](bao-first-order-language.md) $L_I$ with individual variables $x_0, x_1, \dots$.

To each modal formula $\varphi$, associate an $L_I$-[term](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) $t_\varphi$ by structural recursion:

- $t_{p_k} = x_k$ for each propositional variable $p_k$;
- $t_{\neg\psi} = \neg t_\psi$;
- $t_{\psi \vee \chi} = t_\psi \vee t_\chi$;
- $t_{\Box_i \psi} = \neg \Diamond_i \neg t_\psi$ for each $i \in I$.

Let $x_{k_1}, \dots, x_{k_m}$ be the distinct variables occurring in $t_\varphi$, listed in increasing order of index ($k_1 < \dots < k_m$, with $m = 0$ if none occur). The *universally closed equation* translating $\varphi$ is the $L_I$-sentence

$$
\tau(\varphi) := \forall x_{k_1}\cdots\forall x_{k_m}\,(t_\varphi = \top).
$$

## Depends on

- [Normal polymodal logic](../normal-polymodal-logic.md)
- [First-order correspondence language for Boolean algebras with operators](bao-first-order-language.md)
- [Terms of a first-order language](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)

## Proof depends on

None.

## Sources

- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259> (not read; unverified). Locators are to the authors' copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>: §3, pp. 11–12 (identifying modal formulas with BAO-terms, validity as evaluating to $\top$, and the dual operator $\Box_i a = \neg \Diamond_i \neg a$), and §6.3, p. 28 (translating modal formulas into the first-order correspondence language for BAOs).
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer (1981), <https://doi.org/10.1007/978-1-4613-8130-3> (not read; unverified). Locators are to the authors' Millennium Edition (2012 update), ISBN 978-0-9880552-0-9, <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf>: Chapter II, §11, Definition 11.1, p. 71 (identities between terms) and Chapter V, §1, Definitions 1.4, 1.5, 1.8 and 1.10, pp. 192–195 (first-order equations and their universal closures).
