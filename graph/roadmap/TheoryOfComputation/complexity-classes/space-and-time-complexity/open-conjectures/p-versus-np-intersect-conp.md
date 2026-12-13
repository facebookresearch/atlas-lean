# The P versus NP ∩ coNP question

Does every language with polynomial-length certificates for both membership and non-membership lie in P? The question asks whether $\mathsf{P} = \mathsf{NP} \cap \mathsf{coNP}$; the conjecture is that the inclusion $\mathsf{P} \subseteq \mathsf{NP} \cap \mathsf{coNP}$ is strict.

$\mathsf{NP}$ is the class of languages $L \subseteq \{0,1\}^*$ with a polynomial $p$ and a deterministic polynomial-time verifier $V$ such that $x \in L$ exactly when $V(x, w) = 1$ for some $w$ with $|w| \le p(|x|)$; $\mathsf{coNP}$ is the class of complements of $\mathsf{NP}$ languages. A language in $\mathsf{NP} \cap \mathsf{coNP}$ has short certificates for $x \in L$ and, through a second verifier, for $x \notin L$.

**Question.** Is $\mathsf{P} = \mathsf{NP} \cap \mathsf{coNP}$?

Standard candidates for a separating language include the decision version of integer factoring, $\{(N, k) : N \ge 2 \text{ has a prime factor } d \le k\}$, which lies in $\mathsf{NP} \cap \mathsf{coNP}$ via Pratt's succinct primality certificates, and the problems of deciding the winner of parity games (in $\mathsf{UP} \cap \mathsf{coUP}$, Jurdziński) and of mean-payoff games (Zwick and Paterson; see [Solving mean-payoff games is in NP ∩ coNP](../../../omega-automata-and-games/quantitative-games/solving-mean-payoff-games-is-in-np-and-conp.md)).

## Depends on

- [The complexity class P](../../the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../the-classes-p-np-and-conp/np.md)
- [The class coNP](../../the-classes-p-np-and-conp/co-np.md)

## Proof depends on

None.

## What would settle it

- A proof that some language in $\mathsf{NP} \cap \mathsf{coNP}$ is not in $\mathsf{P}$ would settle the question negatively and would imply $\mathsf{P} \ne \mathsf{NP}$.
- A proof of equality would, in particular, put the factoring decision problem in $\mathsf{P}$, and then factoring itself would be solvable in polynomial time by binary search on $k$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Problems once known only to lie in $\mathsf{NP} \cap \mathsf{coNP}$ have later been placed in $\mathsf{P}$: Edmonds's matching theory motivated such good characterizations, and primality, certified by Pratt, is in $\mathsf{P}$ by Agrawal, Kayal and Saxena. Parity games are solvable in quasi-polynomial time (see [Parity games are solvable in quasipolynomial time](../../../omega-automata-and-games/parity-game-algorithms/parity-games-are-solvable-in-quasipolynomial-time.md)), but no polynomial-time algorithm is known for them, for mean-payoff games, or for factoring. If $\mathsf{P} = \mathsf{NP}$ then equality holds; relative to the $\mathsf{PSPACE}$-complete oracle of Baker, Gill and Solovay it holds.

## Sources

- J. Edmonds, "Paths, trees, and flowers", *Canadian Journal of Mathematics* 17 (1965), 449–467, https://doi.org/10.4153/CJM-1965-045-4.
- V. R. Pratt, "Every prime has a succinct certificate", *SIAM Journal on Computing* 4(3) (1975), 214–220, https://doi.org/10.1137/0204018.
- M. Agrawal, N. Kayal and N. Saxena, "PRIMES is in P", *Annals of Mathematics* 160(2) (2004), 781–793, https://doi.org/10.4007/annals.2004.160.781.
- M. Jurdziński, "Deciding the winner in parity games is in UP ∩ co-UP", *Information Processing Letters* 68(3) (1998), 119–124, https://doi.org/10.1016/S0020-0190(98)00150-1.
- U. Zwick and M. Paterson, "The complexity of mean payoff games on graphs", *Theoretical Computer Science* 158(1–2) (1996), 343–359, https://doi.org/10.1016/0304-3975(95)00188-3.
- T. Baker, J. Gill and R. Solovay, "Relativizations of the P =? NP question", *SIAM Journal on Computing* 4(4) (1975), 431–442, https://doi.org/10.1137/0204037.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090.
