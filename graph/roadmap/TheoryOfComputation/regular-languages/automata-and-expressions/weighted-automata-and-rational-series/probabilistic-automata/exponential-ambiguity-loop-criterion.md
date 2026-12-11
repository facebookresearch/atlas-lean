# Two loops with the same label characterize exponential ambiguity

Let $\mathcal N$ be a finite nondeterministic automaton with alphabet $\Sigma$, possibly several initial states, and a transition relation on states for each letter. Call a state *useful* if some accepting path visits it. The automaton is exponentially ambiguous if the number of accepting paths on $w$ is not bounded by any polynomial in $|w|$ over all $w\in\Sigma^*$.

**Criterion.** The automaton is exponentially ambiguous if and only if there are a useful state $q$ and a word $v\in\Sigma^*$ labeling two distinct paths from $q$ back to $q$. The same criterion applies to a probabilistic automaton by taking its underlying nondeterministic automaton. The word $v$ is the same for both paths; two cycles with different labels do not suffice.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)
- [Relation-valued transitions of a nondeterministic automaton](../../cslib-nondeterministic-automata-and-mathlib-nfas/to-nfa.md)

## Proof depends on

None.

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, §2.3, condition EDA and Theorem 5, first equivalence. Bell credits Ibarra and Ravikumar, Reutenauer, and Weber and Seidl. [Author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf).
