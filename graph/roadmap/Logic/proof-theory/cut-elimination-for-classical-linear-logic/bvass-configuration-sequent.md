# Encoding a BVASS configuration as a MELL sequent

Let a branching vector addition system without full zero tests have state set $Q$ and dimension $d$. Choose propositional atoms $p_r$ for $r\in Q$ and $c_i$ for $1\le i\le d$, all pairwise distinct. Encode a configuration $(q,v)$, where $q\in Q$ and $v=(v_1,\ldots,v_d)\in\mathbb N^d$, as the one-sided MELL sequent with one occurrence of $p_q^\perp$ and exactly $v_i$ occurrences of $c_i^\perp$ for each $1\le i\le d$, and no other formulas. Counter literals with $v_i=0$ contribute no occurrences; when $d=0$ the sequent contains only the state literal.

## Depends on

- [One-sided sequent calculus for propositional MELL](mell-sequent-calculus.md)
- [Reachability in branching vector addition systems](bvass-reachability.md)

## Proof depends on

None.

## Sources

- R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL, and Extensions", ACM Transactions on Computational Logic 16(3), article 20 (2015), arXiv:1401.6785v3, §4.2.2, equation (8).
