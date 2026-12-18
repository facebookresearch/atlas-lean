# Saturation computes predecessors of regular sets of pushdown configurations

A pushdown system $\mathcal{P} = (P, \Gamma, \Delta)$ has finite sets $P$ of control locations and $\Gamma$ of stack symbols and a finite set $\Delta$
of [rules](rule.md) $\langle p, \gamma \rangle \hookrightarrow \langle p', w \rangle$ with $p, p' \in P$, $\gamma \in \Gamma$ and $w \in \Gamma^*$. [Configurations](configuration.md) are pairs $\langle p, w \rangle$ with
$w \in \Gamma^*$, the stack read from its top, and such a rule gives the step $\langle p, \gamma w' \rangle \Rightarrow \langle p', w w' \rangle$ for every $w' \in \Gamma^*$. A *$\mathcal{P}$-automaton* $\mathcal{A}$
over the alphabet $\Gamma$ has as states the control locations $P$ and a finite set of further states, a finite set $\to_0$ of transitions and a set $F$ of final
states; it [accepts](accepts.md) $\langle p, w \rangle$ if $p \xrightarrow{w} q$ for some $q \in F$, reading $w$ from the control location $p$. For a set $C$ of configurations, $\mathrm{pre}^*(C)$
is the set of configurations from which some configuration of $C$ is reachable in zero or more steps.

Assume that $\mathcal{A}$ has no transition into a control location. Apply the saturation rule

> if $\langle p, \gamma \rangle \hookrightarrow \langle p', w \rangle \in \Delta$ and $p' \xrightarrow{w} q$ in the current automaton, add the transition $(p, \gamma, q)$

until no transition can be added, which happens after finitely many rounds, since the procedure adds no states and only finitely many transitions exist; the
final states are unchanged. Then the resulting automaton $\mathcal{A}_{\mathrm{pre}^*}$ accepts exactly $\mathrm{pre}^*(L(\mathcal{A}))$.

## Sources

- S. Schwoon, *Model-checking pushdown systems*, PhD thesis, Technische Universität München, 2002, <http://www.lsv.fr/Publis/PAPERS/PDF/schwoon-phd02.pdf>: Definition 3.2 ($\mathcal{P}$-automata), Section 3.1.1 (saturation rule and the no-transition-into-initial-states assumption), Lemmas 3.1–3.2 and Theorem 3.2.
- A. Bouajjani, J. Esparza and O. Maler, "Reachability analysis of pushdown automata: application to model-checking", *CONCUR 1997*, LNCS 1243, Springer, 1997: the original saturation procedure and its correctness proof.
