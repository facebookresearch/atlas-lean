# Abdulla–Jonsson verification of lossy channel systems

For finite-state processes communicating through unbounded lossy FIFO channels, reachability of an upward-closed set of configurations given by a finite basis is decidable, so safety properties observed by finite automata are decidable.

**Theorem (Abdulla and Jonsson, 1996).** A lossy channel system consists of a finite control automaton with states $Q$ and finitely many unbounded FIFO channels over a finite message alphabet $M$, where any message may be lost from any channel at any time; a configuration is a control state with a word over $M$ for each channel. Order configurations by $(q, \bar w) \le (q', \bar w')$ iff $q = q'$ and each $w_i$ is a (scattered) subword of $w'_i$. The following problem is decidable: given a lossy channel system, an initial configuration (control state and channel contents), and a finite set $B$ of configurations, decide whether some configuration of the upward closure $\uparrow B = \{c : b \le c \text{ for some } b \in B\}$ is reachable. In particular control-state reachability is decidable. Consequently, for a safety property given by a finite observer automaton recognizing bad finite prefixes over the alphabet of visible transition labels (or control states) — with spontaneous channel losses treated as silent, unobserved steps — it is decidable whether every run of the system satisfies the safety property.

## Expansion

The subword ordering is a well-quasi-order by Higman's lemma. Formulate transitions via the *weak lossy step* relation $\Rightarrow$, in which a single reliable send, receive, or internal transition may be preceded and followed by arbitrary spontaneous message losses (if message loss is instead modelled as a separate silent step, the bare one-step reliable predecessor of an upward-closed set is not upward closed — e.g., a receive-$a$ step applies to channel $a$ but not directly to $ba$ without first dropping $b$ — so one uses the loss-saturated predecessor $\mathrm{pre}_{\Rightarrow}(U) = \uparrow \mathrm{pre}_{\mathrm{rel}}(\uparrow U)$). With respect to $\Rightarrow$, the transition relation is upward-compatible with the subword ordering, in one weak step: any configuration $c' \ge c$ can first drop messages to $c$ and then match any step from $c$, so $\mathrm{pre}_{\Rightarrow}(U)$ is upward closed whenever $U$ is upward closed. Moreover, from a finite basis $B$ for $U = \uparrow B$, a finite minimal basis for $\mathrm{pre}_{\Rightarrow}(U)$ is effectively computable. A reliable action from control state $q$ to control state $r$ uses only the basis elements $(r, \bar w)$ at its target state $r$, and each of them gives a candidate $(q, \bar w')$: for an internal action $\bar w' = \bar w$; for a receive-$a$ action on channel $i$ prepend $a$ to $w_i$; for a send-$a$ action on channel $i$ drop the trailing $a$ if $w_i$ ends in $a$, and keep $w_i$ otherwise (since the sent $a$ may be lost immediately). The candidates of all actions together generate $\mathrm{pre}_{\Rightarrow}(U)$; removing duplicates and candidates that lie above another candidate leaves a minimal basis. For instance, if the contents $a$ and $b$ of a channel form a basis, sending $a$ gives the candidates $\varepsilon$ and $b$, and $b$ is removed. The backward iteration $U_0 = \uparrow B$, $U_{i+1} = U_i \cup \mathrm{pre}_{\Rightarrow}(U_i)$ stabilizes in finitely many steps because ascending chains of upward-closed sets in a well-quasi-order are finite, and reachability holds iff the initial configuration lies in the limit. Safety properties over finite bad prefixes are decided by taking the synchronous product of the lossy channel system with the observer automaton (with silent message losses leaving the observer state unchanged) and deciding reachability of a rejecting observer state.

Key unstated prerequisites needed before this node is ready for formalization:

- Higman's lemma for the subword ordering
- Computation of finite bases of predecessor sets of upward-closed sets
- Products of lossy channel systems with finite observer automata

## Depends on

- [Lossy channel systems](../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md)

## Proof depends on

- [Coverability is decidable for well-structured transition systems](../../timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)

## Sources

- P. A. Abdulla and B. Jonsson, "Verifying programs with unreliable channels", Information and Computation 127(2) (1996), 91–101, [doi:10.1006/inco.1996.0053](https://doi.org/10.1006/inco.1996.0053) (main decidability theorems).
