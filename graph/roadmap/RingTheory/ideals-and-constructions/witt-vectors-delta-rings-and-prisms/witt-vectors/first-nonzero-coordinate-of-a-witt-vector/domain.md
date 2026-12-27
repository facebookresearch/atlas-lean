# Witt vectors over a domain of characteristic p form an integral domain

Let $p$ be prime and let $R$ be a commutative integral domain of characteristic $p$. Then the $p$-typical Witt ring $W_p(R)$ is an integral domain: its zero and one are distinct, and $uv=0$ for $u,v\in W_p(R)$ implies $u=0$ or $v=0$. The base ring need not be a field or be perfect.

## Sources

- Michiel Hazewinkel, [*Witt vectors. Part 1*](https://arxiv.org/pdf/0804.3888v1), arXiv:0804.3888v1, manuscript revised 20 April 2008, Corollary 6.4, p. 17, for the integral-domain conclusion over a domain of characteristic $p$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.instIsDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Domain.lean#L113 "WittVector.instIsDomain").
