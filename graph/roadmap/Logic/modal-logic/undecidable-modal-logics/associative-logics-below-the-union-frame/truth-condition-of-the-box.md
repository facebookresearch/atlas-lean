# Truth condition of the box in models on associative frames

Let $(X, R, V)$ be a model on an [associative frame](../is-associative.md) $(X, R)$, in which $\varphi \circ \psi$ is true at $x$ if and only if $Rxyz$ for some $y$ at which $\varphi$ is true and some $z$ at which $\psi$ is true, let $S$ be the [relation S](relation-s-of-an-associative-frame.md) of $(X, R)$, and let $\Box\varphi$ be the [box](hooked-arrows-and-box.md) of a formula $\varphi$. Then, for every $x \in X$, $\Box\varphi$ is true at $x$ if and only if $\varphi$ is true at every $y \in X$ with $xSy$.

## Remarks

The source states: "Observe that $\mathbb M, x \Vdash \Box\varphi$ iff for all $y \in X$ such that $xSy$: $\mathbb M, y \Vdash \varphi$," (Remark 4.2, p. 14), for a model $\mathbb M = (X, R, V)$, where "A model is a triple $\mathbb M = (X, R, V)$ where $(X, R)$ is an associative frame" (Definition 2.4, p. 4).

## Depends on

- [The hooked arrows and the box defined from the binary diamond](hooked-arrows-and-box.md)
- [The relation S of an associative frame](relation-s-of-an-associative-frame.md)
- [Is Associative](../is-associative.md)
- [Frame](../frame.md)
- [Satisfies binary Diamond](../satisfies-binary-diamond.md)

## Proof depends on

- [Truth conditions of the hooked arrows in models on associative frames](truth-conditions-of-the-hooked-arrows.md)

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2.4, p. 4; Section 4, Remark 4.2, p. 14.
