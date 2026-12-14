# Function represented in a theory

Let $T$ be a [theory](../essentially-undecidable-theory.md) in a first-order language $L$, let $\sigma = (t_n)_{n \in \mathbb N}$ be a [sequence of numerals](sequence-of-numerals-of-a-theory.md) of $T$, and let $k \in \mathbb N$. A partial function $F : \mathbb N^k \rightharpoonup \mathbb N$ is *represented* in $T$ with respect to $\sigma$ by a formula $\varphi(x_0, \dots, x_{k-1}, y)$ of $L$, whose free variables are among the distinct variables $x_0, \dots, x_{k-1}, y$, if $T$ [proves](../../../../first-order-logic/first-order-natural-deduction/provable.md) the formula

$$\varphi(t_{n_0}, \dots, t_{n_{k-1}}, y) \leftrightarrow y = t_m,$$

in which $y$ is free, whenever $n_0, \dots, n_{k-1}, m \in \mathbb N$ are such that $F(n_0, \dots, n_{k-1})$ is defined and equal to $m$. Here $\varphi(t_{n_0}, \dots, t_{n_{k-1}}, y)$ is obtained from $\varphi$ by substituting $t_{n_i}$ for the free occurrences of $x_i$, for each $i < k$. The function $F$ is *representable* in $T$ with respect to $\sigma$ when some formula represents it. A total function $\mathbb N^k \to \mathbb N$ is read as a partial function defined everywhere.

## Remarks

The source defines: "A partial recursive function (prf) $F : \mathbb N^k \rightharpoonup \mathbb N$ is *represented* w.r.t. $\sigma$ by a formula $\varphi(\overline x, y)$ if $T \vdash \varphi(\underline{n_0}, \dots, \underline{n_{k-1}}, y) \leftrightarrow y = \underline m$ whenever $n_0, \dots, n_{k-1}, m \in \mathbb N$ are such that $F(\overline n) = m$." (Definition 2.2, p. 6), and notes: "Definition 2.2 formally makes sense for representation of *arbitrary* predicates or partial functions in $T$." (p. 7). The page states the definition for every partial function, as the second sentence allows. On the original source the paper says: "In fact, [12] only considers representation of total recursive functions (trf), but it can be obviously generalized to partial functions in the indicated fashion." (p. 6), and, in a footnote, "In the terminology of [12], *definable*." (p. 6), where [12] is Tarski, Mostowski and Robinson, *Undecidable Theories*.

## Depends on

- [Essentially undecidable theory](../essentially-undecidable-theory.md)
- [Sequence of numerals of a theory](sequence-of-numerals-of-a-theory.md)
- [Provability from a set of formulas](../../../../first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

None.

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 2.2, Definition 2.2 and the remarks after it, pp. 6–7.
