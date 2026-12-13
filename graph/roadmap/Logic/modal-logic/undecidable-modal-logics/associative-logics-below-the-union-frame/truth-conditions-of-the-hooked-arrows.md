# Truth conditions of the hooked arrows in models on associative frames

Let $(X, R, V)$ be a model on an [associative frame](../is-associative.md) $(X, R)$, in which $\varphi \circ \psi$ is true at $x$ if and only if $Rxyz$ for some $y$ at which $\varphi$ is true and some $z$ at which $\psi$ is true, and let $\varphi \hookrightarrow \psi$ and $\psi \hookleftarrow \varphi$ be the [hooked arrows](hooked-arrows-and-box.md) of formulas $\varphi$ and $\psi$. Then, for every $x \in X$:

- $\varphi \hookrightarrow \psi$ is true at $x$ if and only if, for all $y, z \in X$ with $Rxyz$, if $\varphi$ is true at $y$, then $\psi$ is true at $z$;
- $\psi \hookleftarrow \varphi$ is true at $x$ if and only if, for all $y, z \in X$ with $Rxyz$, if $\varphi$ is true at $z$, then $\psi$ is true at $y$.

## Remarks

The source states: "It is then readily verified that, given a model $\mathbb M = (X, R, V)$, the semantics of '$\hookrightarrow$' and '$\hookleftarrow$' come down to the following: $\mathbb M, x \Vdash \varphi \hookrightarrow \psi$ iff for all $y, z \in X$ such that $Rxyz$: if $\mathbb M, y \Vdash \varphi$, then $\mathbb M, z \Vdash \psi$. $\mathbb M, x \Vdash \psi \hookleftarrow \varphi$ iff for all $y, z \in X$ such that $Rxyz$: if $\mathbb M, z \Vdash \varphi$, then $\mathbb M, y \Vdash \psi$." (Remark 4.2, p. 14), where "A model is a triple $\mathbb M = (X, R, V)$ where $(X, R)$ is an associative frame" (Definition 2.4, p. 4) and "$\mathbb M, x \Vdash \varphi \circ \psi$ iff there exist $y, z \in X$ such that $\mathbb M, y \Vdash \varphi$; $\mathbb M, z \Vdash \psi$; and $Rxyz$." (Definition 2.6, p. 5).

## Depends on

- [The hooked arrows and the box defined from the binary diamond](hooked-arrows-and-box.md)
- [Is Associative](../is-associative.md)
- [Frame](../frame.md)
- [Satisfies binary Diamond](../satisfies-binary-diamond.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2.4, p. 4, and Definition 2.6, p. 5; Section 4, Remark 4.2, p. 14.
