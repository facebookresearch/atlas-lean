# Repeated factors of the second input divide the Wronskian

Let $f,g$ be polynomials over a field $k$ with decidable equality. For nonzero $g$, write $r(g)$ for the product of its distinct monic irreducible factors, taking an empty product as $1$, and put $r(0)=1$. Use the Wronskian in the original order, $W(f,g)=fg'-f'g$, with primes denoting formal derivatives. Then the polynomial quotient from the second input satisfies

$$g/r(g)\mid W(f,g).$$

This is a divisibility statement about the second input alone. It includes $g=0$ and does not assume that the two inputs are coprime.

## Sources

- J. Baek and S. Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (27 August 2024), §3, Definition 2, p. 4, for the order of the arguments and the sign of the Wronskian. The full assertion about its second input is credited to the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [divRadical_dvd_wronskian_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Radical.lean#L74 "divRadical_dvd_wronskian_right").
