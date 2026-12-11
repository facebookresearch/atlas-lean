# Word values of alternating mean-payoff automata

An alternating mean-payoff automaton has a finite state set $Q$, an initial state $q_I$, a finite alphabet $\Sigma$ and rational weights $\gamma(q,a,q')$. For each state $q$ and letter $a$ its transition relation offers a nonempty family of nonempty successor sets $S\subseteq Q$. Reading $a$, the maximizer chooses one of these sets and the minimizer chooses the next state $q'\in S$. The step has weight $\gamma(q,a,q')$. When all offered sets are singletons the automaton is nondeterministic.

For a fixed infinite word $w$, a run tree $T$ starts at $q_I$. At each node it selects one offered set for the next letter of $w$ and branches to its members. Write $v(\pi)$ for the sequence of weights along an infinite branch $\pi$. The word value is

$$
L_A(w)=\sup_{T\text{ a run tree on }w}\ \inf_{\pi\text{ a branch of }T}
  \operatorname{Val}(v(\pi)),
$$

where $\operatorname{Val}$ is the limit inferior or the limit superior of the averages of the first $n$ weights as $n$ tends to infinity.

## Depends on

- [Mean-payoff automata and their quantitative decision problems](mean-payoff-automata-and-their-quantitative-deci.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Alternating Weighted Automata”](https://doi.org/10.1007/978-3-642-03409-1_2), FCT 2009, §2 (transition sets, nondeterministic special case and run-tree semantics for a value function).
- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §2 (lower and upper mean payoffs and alternating automata).
