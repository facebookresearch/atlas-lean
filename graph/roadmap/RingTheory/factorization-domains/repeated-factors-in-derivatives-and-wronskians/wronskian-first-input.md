# Repeated factors of the first input divide the Wronskian

Let $k$ be a field with decidable equality and let $f,g\in k[X]$. For nonzero $f$, let $r(f)$ be the product of the distinct monic irreducible factors of $f$, or $1$ if there are none. Set $r(0)=1$. Use formal derivatives and the sign convention $W(f,g)=fg'-f'g$. Then

$$f/r(f)\mid W(f,g)\quad\text{in }k[X].$$

The quotient is polynomial division by $r(f)$. No coprimality of $f$ and $g$ is required, and $f=0$ is allowed: in that case this is $0\mid 0$.

## Sources

- J. Baek and S. Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (27 August 2024), §3, Definition 2 and Lemma 2, p. 4, for the sign convention and the divisibility from a nonzero first input. The pinned theorem also includes a zero first input.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [divRadical_dvd_wronskian_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Radical.lean#L66 "divRadical_dvd_wronskian_left").
