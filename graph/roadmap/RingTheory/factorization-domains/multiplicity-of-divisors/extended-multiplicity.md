# Extended multiplicity of an element in a monoid

Let $M$ be a monoid and $a,b\in M$. Write $a^k\mid b$ when $b=a^k c$ for some $c\in M$. The **extended multiplicity** $v_a(b)$ belongs to $\mathbb N\cup\{\infty\}$. If some positive power of $a$ fails to divide $b$, it is the least $n\geq0$ such that $a^{n+1}\nmid b$. If every power divides $b$, its value is $\infty$.

The divisor is on the left in the displayed factorization. No commutativity, primality or factorization hypothesis is part of this definition.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §1.3, pp. 10–11, for the exponent of an integer prime in an integer and its extension to the value infinity at zero. The definition here applies to any pair in a monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [emultiplicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L44 "emultiplicity").
