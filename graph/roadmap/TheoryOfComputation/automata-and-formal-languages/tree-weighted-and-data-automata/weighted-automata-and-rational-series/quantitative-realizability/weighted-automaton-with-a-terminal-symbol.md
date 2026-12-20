# Weighted automaton with a terminal symbol

An automaton with finitely many weighted transitions and a terminal symbol $\dashv$ read exactly on transitions into
final states.

**Definition.** Let $\Sigma$ be an alphabet with a terminal symbol $\dashv \in \Sigma$, let $Q$ be a set of states and $W$ a
set of weights. A *weighted automaton* $A = (Q, q_I, F, \delta, \gamma)$ over $\Sigma$ consists of an initial state
$q_I \in Q$, a finite set $F \subseteq Q$ of final states, a finite transition relation $\delta \subseteq Q \times \Sigma \times Q$,
and a weight $\gamma(t) \in W$ for each transition $t \in \delta$, such that

- every transition leaves a non-final state: $q \notin F$ for every $(q, \sigma, q') \in \delta$;
- a transition enters a final state exactly when it reads the terminal symbol: $q' \in F$ if and only if $\sigma = {\dashv}$, for
  every $(q, \sigma, q') \in \delta$.

Equivalently, $\delta = \delta' \cup \delta_\dashv$ with
$\delta' \subseteq (Q \setminus F) \times (\Sigma \setminus \{\dashv\}) \times (Q \setminus F)$ and
$\delta_\dashv \subseteq (Q \setminus F) \times \{\dashv\} \times F$.

The source takes a finite alphabet and a finite set of states; here $\Sigma$ and $Q$ are arbitrary, and only $F$ and
$\delta$ are finite.

## Sources

- E. Filiot, R. Gentilini, J.-F. Raskin, "Quantitative languages defined by functional automata", *Logical Methods in Computer Science* 11(3), article 14 (2015), [arXiv:1111.0862v4](https://arxiv.org/abs/1111.0862v4): Section 2, p. 5 (weighted automata, with the transition relation $\delta = \delta' \cup \delta_\dashv$).
