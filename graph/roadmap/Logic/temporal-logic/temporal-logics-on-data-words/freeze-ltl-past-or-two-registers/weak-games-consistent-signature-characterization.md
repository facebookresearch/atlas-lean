# Positional determinacy and consistent signature characterization of weak games

**Theorem (Demri and Lazić, Theorem 2.4).** Let $G = \langle P, P_1, P_2, \to, \rho \rangle$ be a [weak game](weak-games-and-consistent-signature-assignments.md).

1. For every [consistent signature assignment](weak-games-and-consistent-signature-assignments.md) $\alpha : W \to \mathbb N$ for $G$ and every position $p \in W = \mathrm{dom}(\alpha)$, player $1$ has a positional winning strategy from $p$.
2. There exists a consistent signature assignment $\alpha : W \to \mathbb N$ for $G$ such that for every position $p \in P \setminus W$, player $2$ has a positional winning strategy from $p$.

As immediate consequences:

- *Positional determinacy:* for every position $p \in P$, either player $1$ or player $2$ has a positional winning strategy from $p$.
- *Signature characterization:* for every position $p \in P$, there exists a consistent signature assignment $\alpha$ for $G$ with $p \in \mathrm{dom}(\alpha)$ if and only if player $1$ has a positional winning strategy from $p$.

## Depends on

- [Weak games and consistent signature assignments](weak-games-and-consistent-signature-assignments.md)

## Proof depends on

None.

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 2.4, Theorem 2.4 and its corollaries (pp. 6–7).
- Igor Walukiewicz, "Pushdown processes: Games and model-checking", *Information and Computation* 164(2):234–263, 2001, Lemma 10 (not read; unverified), cited by Demri and Lazić (p. 6) for part (2).
