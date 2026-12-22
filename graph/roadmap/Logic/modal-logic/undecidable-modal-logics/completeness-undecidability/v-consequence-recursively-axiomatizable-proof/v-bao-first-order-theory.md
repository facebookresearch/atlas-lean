# First-order axiom system for completely additive BAOs

Fix a finite modal signature $I$ and its [first-order correspondence language](bao-first-order-language.md) $L_I$. The *first-order theory of BAOs* for signature $I$, written $T_{\mathrm{BAO}}(I)$, is the finite set of $L_I$-sentences consisting of the universal closures of:

- the lattice identities for $\vee$ and $\wedge$: commutativity ($x \vee y = y \vee x$ and $x \wedge y = y \wedge x$), associativity ($x \vee (y \vee z) = (x \vee y) \vee z$ and $x \wedge (y \wedge z) = (x \wedge y) \wedge z$), idempotence ($x \vee x = x$ and $x \wedge x = x$) and absorption ($x = x \vee (x \wedge y)$ and $x = x \wedge (x \vee y)$);
- the distributive law $x \wedge (y \vee z) = (x \wedge y) \vee (x \wedge z)$;
- the bound and complement identities $x \wedge \bot = \bot$, $x \vee \top = \top$, $x \wedge \neg x = \bot$ and $x \vee \neg x = \top$;
- for each $i \in I$, the operator identities $\Diamond_i \bot = \bot$ and $\Diamond_i(x \vee y) = \Diamond_i x \vee \Diamond_i y$.

The *first-order theory of $\mathcal V$-BAOs* for signature $I$, written $T_{\mathcal V}(I)$, is the finite set of $L_I$-sentences obtained by adding to $T_{\mathrm{BAO}}(I)$, for each $i \in I$, the sentence expressing [condition (R)](../v-bao-first-order-proof/condition-r.md) for $\Diamond_i$ (with $x \le y$ written as $x \wedge y = x$):

$$
\forall a\,\forall b\,\bigl(a \wedge \Diamond_i b \ne \bot \;\Longrightarrow\;
\exists c\,(c \ne \bot \land (c \wedge b = c) \land
\forall d\,((d \ne \bot \land (d \wedge c = d)) \Longrightarrow a \wedge \Diamond_i d \ne \bot))\bigr).
$$

## Depends on

- [First-order correspondence language for Boolean algebras with operators](bao-first-order-language.md)
- [Condition (R) for an operator of a Boolean algebra with operators](../v-bao-first-order-proof/condition-r.md)

## Proof depends on

None.

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer (1981), <https://doi.org/10.1007/978-1-4613-8130-3> (not read; unverified). Locators are to the authors' Millennium Edition (2012 update), ISBN 978-0-9880552-0-9, <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf>: Chapter I, §1, Definition 1.1, p. 4 (lattice identities L1–L4); Chapter I, §3, Definition 3.1, p. 10 (distributive law D1); Chapter IV, §1, Definition 1.1, pp. 116–117 (Boolean algebra axioms B1–B3); and Chapter V, §1, Definition 1.10, p. 195 (universal closure of an identity).
- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259> (not read; unverified). Locators are to the authors' copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>: §3, pp. 10–11 (unary operators preserving finite joins including $\bot$); Remark 3.4, p. 13 (polymodal convention); §4, p. 15 (condition (R) in the correspondence language); and Corollary 4.5, p. 17 ($\mathcal V = \mathcal R$).
