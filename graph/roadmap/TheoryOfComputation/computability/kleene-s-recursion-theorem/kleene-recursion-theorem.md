# Kleene's recursion theorem with primitive recursive index

Let $(e, x_1, \dots, x_n) \mapsto \{e\}(x_1, \dots, x_n)$ ($n \ge 1$) be any numbering of the partial recursive functions satisfying the enumeration and primitive recursive $S^m_n$ properties of [Kleene's enumeration and s-m-n theorems](../kleene-normal-form-and-smn-theorem.md). Then for every $k \ge 1$ there exists a unary primitive recursive function $r_k : \mathbb{N} \to \mathbb{N}$ such that, for every $f \in \mathbb{N}$ and all $x_1, \dots, x_k \in \mathbb{N}$,

$$\{r_k(f)\}(x_1, \dots, x_k) \simeq \{f\}(x_1, \dots, x_k, r_k(f)),$$

where $\simeq$ denotes Kleene equality. In particular, for every $(k + 1)$-ary partial recursive function $F : \mathbb{N}^{k + 1} \rightharpoonup \mathbb{N}$, there exists $e \in \mathbb{N}$ (obtained primitive-recursively from any index of $F$) such that $\{e\}(x_1, \dots, x_k) \simeq F(x_1, \dots, x_k, e)$ for all $x_1, \dots, x_k \in \mathbb{N}$.

## Remarks

Van Oosten states this as Kleene's Recursion Theorem (Theorem 2.4.3, p. 21, citing S. C. Kleene (1938) (not read; unverified)), noting that it is often called the Second Recursion Theorem. Van Oosten states and proves the theorem for the numbering of his Theorem 2.3.1; his proof uses only the enumeration theorem and the primitive recursive functions $S^1_k$ and $S^1_{k+1}$, so the statement for any numbering with these two properties is derived here. [Rogers's fixed-point theorem for acceptable numberings](../undecidable-properties-of-programs/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md) states the non-uniform unary fixed-point theorem for an arbitrary acceptable numbering without asserting primitive recursive dependence on the index.

## Depends on

- [Kleene's enumeration and s-m-n theorems](../kleene-normal-form-and-smn-theorem.md)

## Proof depends on

None.

## Sources

- J. van Oosten, *Basic Computability Theory*, lecture notes, Department of Mathematics, Utrecht University, 1993, revised 2013, <https://webspace.science.uu.nl/~ooste110/syllabi/compthmoeder.pdf>: Chapter 2, Section 2.4, Theorem 2.4.3 and its proof, p. 21 (and Corollary 2.4.4, p. 21, applying it to primitive recursion on indices).
