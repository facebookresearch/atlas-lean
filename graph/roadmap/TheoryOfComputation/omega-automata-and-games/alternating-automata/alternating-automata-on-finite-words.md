# Alternating automata on finite words

Let $\Sigma$ be a finite nonempty alphabet and $S$ a finite set of states. An alternating
finite-word automaton on these sets consists of an initial state $s_0 \in S$, a set of
final states $F \subseteq S$, and a transition function
$\rho \colon S \times \Sigma \to \mathcal{B}^+(S)$. The initial state makes $S$ nonempty.
Here $\mathcal{B}^+(S)$ is the syntax of positive Boolean formulas over $S$: its constructors
are a variable for each state, the constants true and false, and binary conjunction and
disjunction. There is no negation constructor.

## Related topics

- [Runs of alternating automata on finite words](finite-word-runs.md)
- [Existence of an accepting run](exists-accepting-iff.md) and
  [accepted language membership](mem-language-iff.md)
- [Satisfaction of a disjunction of successors](satisfies-disjoin.md)
- [NFA embedding from one start state](language-of-nfafrom.md) and
  [NFA embedding with a fresh start state](language-of-nfa.md)

## Sources

- M. Y. Vardi, *An automata-theoretic approach to linear temporal logic*, in *Logics for
  Concurrency: Structure versus Automata*, LNCS 1043, Springer, 1996, pp. 238–266;
  [author's posted version](https://www.cs.rice.edu/~vardi/papers/banff94rj.pdf), §2.5,
  definition of positive Boolean formulas and alternating automata.
