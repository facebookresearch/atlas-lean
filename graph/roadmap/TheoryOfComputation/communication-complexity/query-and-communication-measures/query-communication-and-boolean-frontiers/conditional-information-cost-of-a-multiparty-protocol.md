# Conditional information cost of a multiparty protocol

Let $B$ be a finite set, $k \ge 1$, $K \subseteq B^k$ a set of legal inputs and $f : K \to \{0, 1\}$ (a promise problem, or a total function when $K = B^k$), and let $\mathbf{X} \in K$ and $D$ be finite-valued random variables. Let $P$ be a randomized $k$-party [number-in-hand protocol](number-in-hand-blackboard-protocols.md) for $f$, whose random bits are independent of $(\mathbf{X}, D)$, and let $M(\mathbf{X})$ be its transcript on the input $\mathbf{X}$. The *conditional information cost* of $P$ with respect to $\mathbf{X}$ and $D$ is the conditional mutual information

$$\mathrm{icost}(P; \mathbf{X} \mid D) = I\bigl(M(\mathbf{X}) : \mathbf{X} \mid D\bigr),$$

with logarithms to base $2$. For $\varepsilon\ge0$, the *conditional $\varepsilon$-error information complexity* $\mathrm{IC}_\varepsilon(f; \mathbf{X} \mid D)$ of $f$ with respect to $\mathbf{X}$ and $D$ is the infimum of the conditional information costs of randomized $\varepsilon$-error protocols for $f$; an $\varepsilon$-error protocol for a promise problem need only have error at most $\varepsilon$ on the legal inputs.

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, <https://doi.org/10.4230/LIPIcs.STACS.2009.1846>: Sections 2.2 (entropy and conditional mutual information) and 2.3, Definition 2.3.
- Z. Bar-Yossef, T. S. Jayram, R. Kumar and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, <https://doi.org/10.1016/j.jcss.2003.11.006>: Section 4, Definitions 4.4 and 4.5, the two-party conditional information cost and complexity of a function $f : K \to \{0, 1\}$ on a set $K$ of legal inputs.
