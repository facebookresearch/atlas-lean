# Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$

The class $\mathrm{MIP}$ of languages with classical multi-prover interactive proofs equals the class of languages decided by a probabilistic polynomial-time verifier with query access to a fixed exponential-size proof oracle, bridging $\mathrm{MIP}$ to $\mathrm{PCP}$s.

## Statement

Recall that a language $L \subseteq \{0,1\}^*$ belongs to $\mathrm{MIP}$ if there exist $k = \mathrm{poly}(n) \ge 2$ and a probabilistic polynomial-time verifier $V$ interacting with $k$ non-communicating computationally unbounded provers $P_1, \dots, P_k$ with completeness $\ge 2/3$ on $x \in L$ and soundness $\le 1/3$ against all prover strategies on $x \notin L$. Then $L \in \mathrm{MIP}$ if and only if there exists a probabilistic polynomial-time oracle verifier $V^\pi$ such that:

1. if $x \in L$, there exists a proof oracle $\pi : \{0,1\}^{\mathrm{poly}(|x|)} \to \{0,1\}$ with $\Pr[V^\pi(x) = 1] \ge 2/3$;
2. if $x \notin L$, then for every oracle $\pi$, $\Pr[V^\pi(x) = 1] \le 1/3$.

Equivalently, $\mathrm{MIP} = \mathrm{PCP}(\mathrm{poly}(n), \mathrm{poly}(n))$, and two provers always suffice to simulate any polynomial number of provers.

## Proof

Because optimal prover strategies may be taken deterministic by convexity, any fixed deterministic strategy tuple $(P_1, \dots, P_k)$ is encoded as an exponential-size oracle table $\pi$ answering every prefix-transcript query, so every $\mathrm{MIP}$ verifier is simulated by an oracle verifier. Conversely, given an oracle verifier $V^\pi$ making $q = \mathrm{poly}(n)$ queries to $\pi$, first amplify $V^\pi$ by $t = O(\log q)$ independent repetitions (taking majority vote) so that the amplified verifier makes $q' = q t = O(q \log q) = \mathrm{poly}(n)$ queries and has both completeness error and soundness error at most $1 / (10 q')$ (achievable since $2^{-\Omega(t)} \le 1/(10 q t)$ for $t = c \log q$). A two-prover protocol then simulates the amplified verifier by sending all $q'$ queries to $P_1$ (treating $P_1$ as the oracle) and independently choosing one uniformly random query $u_i$ among the $q'$ queries to ask $P_2$, rejecting if $P_2$'s answer disagrees with $P_1$'s. Honest provers fail with probability at most $1 / (10 q')$, whereas if $P_1$ deviates from the fixed oracle defined by $P_2$ to make the verifier accept, the consistency check catches the discrepancy with probability at least $1 / q'$, leaving an $\Omega(1/q')$ gap; repeating $O(q')$ times amplifies completeness above $2/3$ and soundness below $1/3$.

## Depends on

- [Promise class PCP(r, q)](../../../../computational-complexity/pcp-and-inapproximability/pcp-verifiers-and-local-tests/promise-class-pcp.md)

## Proof depends on

- [Promise class PCP(r, q)](../../../../computational-complexity/pcp-and-inapproximability/pcp-verifiers-and-local-tests/promise-class-pcp.md)
- [Independent repetition multiplies acceptance probabilities](../../../../computational-complexity/pcp-and-inapproximability/pcp-verifiers-and-local-tests/independent-repetition-of-local-tests.md)

## Background

- [IP = PSPACE (Shamir)](../../ip-eq-pspace.md): Single-prover interactive proofs characterize $\mathrm{PSPACE}$ rather than $\mathrm{NEXP}$.

## Sources

- L. Fortnow, J. Rompel, and M. Sipser, "On the power of multi-prover interactive protocols", *Theoretical Computer Science* 134(2):545–557, 1994, Theorem 1, [https://doi.org/10.1016/0304-3975(94)90251-8](https://doi.org/10.1016/0304-3975(94)90251-8).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Section 8.5, [https://doi.org/10.1017/CBO9780511804090](https://doi.org/10.1017/CBO9780511804090).
