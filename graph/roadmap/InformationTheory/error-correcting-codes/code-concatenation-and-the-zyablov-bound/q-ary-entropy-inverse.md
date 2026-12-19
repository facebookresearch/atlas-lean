# Increasing branch of the $q$-ary entropy

For every integer $q\ge 2$, the base-$q$
entropy $H_q(p)=p\log_q(q-1)-p\log_q p-(1-p)\log_q(1-p)$, with $0\log_q 0=0$,
is a continuous strictly increasing bijection from $[0,1-1/q]$ onto $[0,1]$.

## Remarks

Another page states the inverse of this restriction: [Inverse $q$-ary entropy](qary-entropy-inv.md).

## Sources

- [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (26 August 2025, Definition 3.3.1 and Figure 3.1, p. 61)](<https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>) (archived copy of this edition: <https://web.archive.org/web/20251207164817/https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>) for the definition of $H_q$ for integer $q\ge 2$ and $0\le p\le 1$, and for its value $1$ at $1-1/q$; [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (26 August 2025, §3.3.2, p. 67)](<https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>) for the bijection of $[0,1-1/q]$ onto $[0,1]$. Continuity and strict increase on $[0,1-1/q]$ are derived here from the natural-logarithm versions in Mathlib, [Real.qaryEntropy_continuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L241-L244) and [Real.qaryEntropy_strictMonoOn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L371-L388).
