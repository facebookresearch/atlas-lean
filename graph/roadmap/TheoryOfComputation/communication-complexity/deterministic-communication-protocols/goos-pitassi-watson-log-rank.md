# Göös–Pitassi–Watson theorem: quadratic separation between communication complexity and log-rank

Deterministic communication complexity can be quadratically larger than the logarithm of the real rank of the communication matrix, refuting any sub-quadratic upper bound in the Log-Rank Conjecture.

**Theorem (Göös, Pitassi, and Watson, 2015/2018).** There exists an explicit family of total Boolean functions $F_n : \{0, 1\}^n \times \{0, 1\}^n \to \{0, 1\}$ whose real communication matrices $M_{F_n}$ satisfy

$$
D(F_n) = \Omega\!\left(\frac{(\log_2 \operatorname{rank}(M_{F_n}))^2}{\log \log \operatorname{rank}(M_{F_n})}\right).
$$

Equivalently, deterministic communication complexity can exceed $\log_2 \operatorname{rank}(M_{F_n})$ by a near-quadratic power.

## Depends on

- [Log-rank lower bound](log-rank-le-comm-complexity.md)
- [The log-rank conjecture (open)](log-rank-conjecture.md)

## Proof depends on

- [Log-rank lower bound](log-rank-le-comm-complexity.md)
- [Decision-tree depth and degree of a Boolean function](../query-and-communication-measures/decision-tree-depth-and-degree-of-a-boolean.md)

## Expansion

State and prove two pillars: (1) the Göös–Pitassi–Watson deterministic query-to-communication lifting theorem: for any total (or partial) Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ and the indexing gadget $\mathrm{IND}_m : [m] \times \{0, 1\}^m \to \{0, 1\}$ with $m = n^{O(1)}$, $D(f \circ \mathrm{IND}_m^n) = \Theta(D^{\mathrm{dt}}(f) \log n)$; and (2) the explicit construction of a total Boolean function $f$ (the cheated-pointer / Ben-David–Blais–Göös–Maystre / GPW pointer function) with unambiguous $1$-certificate / partition number $2^{O(\sqrt{n} \log n)}$ (hence $\log \operatorname{rank}(M_{f \circ \mathrm{IND}}) = O(\sqrt{n} \log n)$) and deterministic decision-tree depth $D^{\mathrm{dt}}(f) = \Omega(n)$.

## Sources

- M. Göös, T. Pitassi, and T. Watson, "Deterministic communication vs. partition number", *SIAM Journal on Computing* 47(6) (2018), 2435–2450 (conference version: *FOCS 2015*, 1077–1088).
