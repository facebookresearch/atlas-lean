# Resolvent of the state-discounted path series

Let $S$ be a finite set with decidable equality, $P$ a real nonnegative matrix whose rows sum
to one, $r:S\to\mathbb R$ a reward, and $0\le d(s)<1$ at every state. Put
$M_{ij}=d(i)P_{ij}$ and $b_i=(1-d(i))r(i)$. The matrix $I-M$ is nonsingular. For each initial
state $s$ the series of expected stage contributions converges to the $s$-coordinate of
$(I-M)^{-1}b$. At stage $k$ the contribution is summed over paths of length $k$: multiply the
transition probabilities and continuation factors along the path by $b$ at its endpoint.

## Sources

- Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1), 8 June 2010, §4, proof of Lemma 4, (7)–(10); *EPTCS* 25 (2010), 7–21.
