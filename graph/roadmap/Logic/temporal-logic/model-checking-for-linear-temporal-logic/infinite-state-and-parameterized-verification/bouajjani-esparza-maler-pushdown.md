# Bouajjani–Esparza–Maler pushdown reachability

For a pushdown system, the set of predecessors of a regular set of configurations is regular and computable in polynomial time by automaton saturation, which yields linear temporal logic model checking for pushdown systems.

**Theorem (Bouajjani, Esparza and Maler, 1997).** Let $\mathcal P = (Q, \Gamma, \Delta)$ be a pushdown system with control states $Q$, stack alphabet $\Gamma$ and transitions $\Delta$, and let $C \subseteq Q \times \Gamma^*$ be a regular set of configurations given by a finite automaton $\mathcal A$. Then the set $\mathrm{pre}^*(C)$ of configurations from which some configuration of $C$ is reachable, and the set $\mathrm{post}^*(C)$ of configurations reachable from $C$, are regular, and automata recognizing them are computable in time polynomial in $|\mathcal P|$ and $|\mathcal A|$. Consequently, model checking linear temporal logic and the alternation-free modal $\mu$-calculus over pushdown systems is decidable, for LTL in time polynomial in $|\mathcal P|$ and exponential in the formula.

## Expansion

The saturation procedure adds transitions to $\mathcal A$: whenever $\mathcal P$ has a rule $(p, \gamma) \to (p', w)$ and $\mathcal A$ can read $w$ from state $p'$ to $s$, a transition $p \xrightarrow{\gamma} s$ is added, until no rule applies; termination is polynomial because states are not added. For LTL, the product of $\mathcal P$ with a Büchi automaton for the negated formula is analysed for repeating heads, configurations from which an accepting state can be visited infinitely often, computed by saturation and a graph analysis.

Key unstated prerequisites needed before this node is ready for formalization:

- Multi-automata recognizing regular sets of pushdown configurations
- Repeating heads of Büchi pushdown systems and their characterization by reachability

## Depends on

None.

## Proof depends on

- [Vardi–Wolper translation with an exponential state bound](../exists-buchi-card-le.md)

## Sources

- A. Bouajjani, J. Esparza and O. Maler, "Reachability analysis of pushdown automata: application to model-checking", in *CONCUR '97*, Lecture Notes in Computer Science 1243, Springer (1997), 135–150, [doi:10.1007/3-540-63141-0_10](https://doi.org/10.1007/3-540-63141-0_10) (main theorems).
