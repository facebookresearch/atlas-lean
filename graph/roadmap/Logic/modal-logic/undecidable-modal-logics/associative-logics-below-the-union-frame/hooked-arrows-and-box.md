# The hooked arrows and the box defined from the binary diamond

In the language $\mathcal L$ of [associative normal modal logic](../associative-normal-modal-logic.md), the [formulas](../formula-2.md) built from the propositional variables $p_0, p_1, \dots$ by $\bot$, $\neg$, $\vee$ and the [binary diamond](../binary-diamond.md) $\circ$, write $\top = \neg\bot$ and $\varphi \wedge \psi = \neg(\neg\varphi \vee \neg\psi)$. For formulas $\varphi$ and $\psi$, the *hooked arrows* and the *box* are the formulas

$$
\varphi \hookrightarrow \psi = \neg(\varphi \circ \neg\psi), \qquad \psi \hookleftarrow \varphi = \neg(\neg\psi \circ \varphi),
$$

$$
\Box\varphi = (\top \hookrightarrow \varphi) \wedge \big((\varphi \hookleftarrow \top) \wedge ([\top \hookrightarrow \varphi] \hookleftarrow \top)\big).
$$

## Remarks

The source states: "We abbreviate $\varphi \hookrightarrow \psi := \neg(\varphi \circ \neg\psi)$, and $\psi \hookleftarrow \varphi := \neg(\neg\psi \circ \varphi)$." and "Additionally, we define a unary operator '$\Box$' as $\Box\varphi := (\top \hookrightarrow \varphi) \wedge (\varphi \hookleftarrow \top) \wedge ([\top \hookrightarrow \varphi] \hookleftarrow \top)$" (Remark 4.2, p. 14), in a language where "The connectives $\wedge, \to, \leftrightarrow$ and the constants $\bot, \top$ are defined as usual." (Definition 2.1, p. 3). The page adds the readings of $\top$ and $\wedge$ above and the bracketing of the conjunction in $\Box\varphi$.

## Depends on

- [Associative normal modal logic](../associative-normal-modal-logic.md)
- [Formula](../formula-2.md)
- [Binary Diamond](../binary-diamond.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2.1, p. 3; Section 4, Remark 4.2, p. 14.
