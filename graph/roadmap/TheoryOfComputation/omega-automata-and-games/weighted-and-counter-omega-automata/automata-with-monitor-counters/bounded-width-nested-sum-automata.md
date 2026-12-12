# Bounded width for nested weighted automata with sum-valued slaves

A nested weighted automaton on a finite alphabet $\Sigma$ has a master automaton on infinite words, a value function $f$ on infinite sequences of integers, and a finite family of slave automata on finite words. Each master transition names one slave to invoke at the current input position. That invocation reads a finite prefix of the remaining input. A nonempty accepting slave run returns the sum of its integer transition weights; an accepting run on the empty word is silent.

A run on $w\in\Sigma^\omega$ is accepting if the master visits an accepting state infinitely often, every invoked slave run ends in an accepting state, and infinitely many invocations are non-silent. The master applies $f$ to the non-silent returns in **invocation order**, not completion order. The word value is the infimum of the accepting run values, or $+\infty$ if there is no accepting run. The automaton is deterministic when the master and all slaves are deterministic and the accepting states of each slave have no outgoing transitions.

An automaton has **bounded width** if there is a $k\in\mathbb N$ such that at every position of every accepting run at most $k$ slave invocations are active. When such a bound exists, the **width** is the least such $k$. It counts simultaneous invocations, not the number of different slave automata.

## Depends on

This node has no prerequisites.

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger and J. Otop, [“Quantitative Automata under Probabilistic Semantics”](https://arxiv.org/pdf/1604.06764v4), *Logical Methods in Computer Science* 15(3):16 (2019), §2, pp. 16:5–7 (runs, sum and silent moves), and §3.2, pp. 16:9–10 (semantics, determinism and width).
