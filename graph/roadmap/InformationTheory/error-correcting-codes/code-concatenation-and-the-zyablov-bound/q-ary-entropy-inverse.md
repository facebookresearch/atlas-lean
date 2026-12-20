# Increasing inverse of the q-ary entropy

For an integer $q\ge 2$, define the entropy in base $q$ by

$$
H_q(p)=p\log_q(q-1)-p\log_q p-(1-p)\log_q(1-p),\qquad 0\le p\le 1,
$$

where a term $0\log_q 0$ is zero. With $a_q=1-1/q$, the restriction of $H_q$ to $[0,a_q]$ is a continuous strictly increasing bijection onto $[0,1]$. Write $H_q^{-1}:[0,1]\to[0,a_q]$ for the inverse of this restriction, not an inverse on the whole interval $[0,1]$ of inputs.

## Proof depends on

- [Unfolding of Mathlib's q-ary entropy function](../hamming-space-bounds/bounds-on-code-size/qary-entropy-eq.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Proof outline

Divide the natural-logarithm version by $\ln q>0$ to retain continuity and strict increase on $[0,a_q]$. The endpoints have values $0$ and $1$: at $a_q=(q-1)/q$, use $\log_q a_q=\log_q(q-1)-1$ and $\log_q(1-a_q)=-1$. The intermediate value theorem gives surjectivity onto the stated range, and strict increase gives uniqueness.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), August 26, 2025, Definition 3.3.1 and Figure 3.1, p. 61; Section 10.2 uses the inverse branch.
- Pinned Mathlib [`Real.qaryEntropy_continuous`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L241-L244) and [`Real.qaryEntropy_strictMonoOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L371-L388) for the natural-logarithm version.
