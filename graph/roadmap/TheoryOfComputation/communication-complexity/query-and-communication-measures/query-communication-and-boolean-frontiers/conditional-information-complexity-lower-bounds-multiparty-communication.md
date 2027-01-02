# Conditional information complexity lower-bounds multiparty communication

Let $B$ be a finite set, $k \ge 1$, $K \subseteq B^k$ a set of legal inputs and $f : K \to \{0, 1\}$, a promise problem or (for $K = B^k$) a total function, and let $\mathbf{X} \in K$ and $D$ be finite-valued random variables. For $\varepsilon\ge0$, the [$\varepsilon$-error randomized communication complexity](number-in-hand-blackboard-protocols.md) of $f$ in the number-in-hand model is at least its [conditional $\varepsilon$-error information complexity](conditional-information-cost-of-a-multiparty-protocol.md):

$$R_\varepsilon(f) \ge \mathrm{IC}_\varepsilon(f; \mathbf{X} \mid D).$$

## Depends on

- [Number-in-hand blackboard protocols](number-in-hand-blackboard-protocols.md)
- [Conditional information cost of a multiparty protocol](conditional-information-cost-of-a-multiparty-protocol.md)

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, <https://doi.org/10.4230/LIPIcs.STACS.2009.1846>: Theorem 2.4, stated there for total $f$.
- Z. Bar-Yossef, T. S. Jayram, R. Kumar and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, <https://doi.org/10.1016/j.jcss.2003.11.006>: Propositions 4.3 and 4.6 and Corollary 4.7, stated for $f : K \to \{0, 1\}$ on a set $K$ of legal inputs. The transcript entropy bounds the information revealed; for the conditioning step the protocol coins are independent of the joint pair $(\mathbf{X},D)$.
