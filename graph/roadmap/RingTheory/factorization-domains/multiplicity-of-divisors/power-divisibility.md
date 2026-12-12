# A power divides exactly up to the extended multiplicity

For $a,b$ in a monoid, let $v_a(b)$ be the extended multiplicity of $a$ as a left divisor of $b$. For every natural number $k$,

$$a^k\mid b\quad\Longleftrightarrow\quad k\leq v_a(b).$$

On the left this means that $b=a^k c$ for some $c$. On the right every finite $k$ is below or equal to $\infty$. This includes $k=0$.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §1.3, (1.4) on p. 10 and its extension on p. 11, for divisibility of integers, applied to powers of a prime. The monoid criterion does not assume that $a$ is prime.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [pow_dvd_iff_le_emultiplicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L272 "pow_dvd_iff_le_emultiplicity").
