# Bouajjani–Esparza–Maler pushdown reachability

For a pushdown system, the set of predecessors of a regular set of configurations is regular and computable in polynomial time by automaton saturation, which yields linear temporal logic model checking for pushdown systems.

**Theorem (Bouajjani, Esparza and Maler, 1997).** Let $\mathcal P = (Q, \Gamma, \Delta)$ be a pushdown system with control states $Q$, stack alphabet $\Gamma$ and transitions $\Delta$, and let $C \subseteq Q \times \Gamma^*$ be a regular set of configurations given by a finite automaton $\mathcal A$. Then the set $\mathrm{pre}^*(C)$ of configurations from which some configuration of $C$ is reachable, and the set $\mathrm{post}^*(C)$ of configurations reachable from $C$, are regular, and automata recognizing them are computable in time polynomial in $|\mathcal P|$ and $|\mathcal A|$. Consequently, model checking linear temporal logic and the alternation-free modal $\mu$-calculus over pushdown systems is decidable, for LTL in time polynomial in $|\mathcal P|$ and exponential in the formula.

## Expansion

The saturation procedure for $\mathrm{pre}^*(C)$ starts from an automaton $\mathcal A$ for $C$ in a special form: it has a different initial state for each control state $p \in Q$, again called $p$, no transition enters an initial state, and $\mathcal A$ accepts $(p, w)$ if it can read $w$ from $p$ to a final state. Every finite automaton for $C$ can be brought into this form in polynomial time by adding new initial states. Then transitions are added to $\mathcal A$: whenever $\mathcal P$ has a rule $(p, \gamma) \to (p', w)$ and $\mathcal A$ can read $w$ from state $p'$ to $s$, a transition $p \xrightarrow{\gamma} s$ is added, until no rule applies; termination is polynomial because states are not added.

The special form is needed. Let the only rule be $(q, B) \to (q, \varepsilon)$, and let an automaton have the single transition $p \xrightarrow{A} q$ and the final state $q$, where $q$ is also the initial state for the control state $q$. The procedure would add $q \xrightarrow{B} q$, and then $(p, AB)$ would be accepted, although no rule applies to this configuration and it is not in $C$.

For LTL, the product of $\mathcal P$ with a Büchi automaton for the negated formula is analysed. A *head* is a pair of a control state and a top stack symbol of the product. It is *repeating* if the product, started at this head with an empty stack below the top symbol, can reach a configuration with the same head again in at least one step, passing through an accepting state; the stack may have become longer. The formula fails from a configuration if and only if a configuration with a repeating head is reachable from it in the product. The repeating heads are computed by saturation and a graph analysis.

Key unstated prerequisites needed before this node is ready for formalization:

- Multi-automata recognizing regular sets of pushdown configurations, with separate initial states that no transition enters
- Repeating heads of Büchi pushdown systems and their characterization by reachability

## Depends on

None.

## Proof depends on

- [Vardi–Wolper translation with an exponential state bound](../exists-buchi-card-le.md)

## Sources

- A. Bouajjani, J. Esparza and O. Maler, "Reachability analysis of pushdown automata: application to model-checking", in *CONCUR '97*, Lecture Notes in Computer Science 1243, Springer (1997), 135–150, [doi:10.1007/3-540-63141-0_10](https://doi.org/10.1007/3-540-63141-0_10) (main theorems).
