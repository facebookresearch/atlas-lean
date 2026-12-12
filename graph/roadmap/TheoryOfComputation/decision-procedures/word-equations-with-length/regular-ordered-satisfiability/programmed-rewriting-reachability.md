# Reachability with programmed rewriting rules

A programmed rewriting instance asks whether a fixed list of replacements, used once each in the given order, takes a start word to a target word. Only the occurrence to replace is chosen at each step.

Let $A$ be a finite alphabet, $r \ge 0$, and let $u_{\mathrm{start}},u_{\mathrm{end}} \in A^*$ be words. For every $1 \le i \le r$ let $w_i,w'_i \in A^*$. The instance of rewriting with programmed rules (REP) is positive if there are words $u_0,\ldots,u_r$ and contexts $p_i,q_i$ over $A$ such that $u_0=u_{\mathrm{start}}$, $u_r=u_{\mathrm{end}}$, and, for each $i$,

$$u_{i-1}=p_iw_iq_i,\qquad u_i=p_iw'_iq_i.$$

All words and the list of rules are given explicitly. There is no choice of rule, no skipping or repetition of a list entry, and no simultaneous replacement of other occurrences. An empty left-hand side can be replaced at any gap, including the two ends. An empty list tests equality of the endpoints.

## Depends on

None.

## Proof depends on

None.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, “The Hardness of Solving Simple Word Equations,” MFCS 2017, LIPIcs 83, Article 18, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Problem 5, pp. 18:5–18:6.
