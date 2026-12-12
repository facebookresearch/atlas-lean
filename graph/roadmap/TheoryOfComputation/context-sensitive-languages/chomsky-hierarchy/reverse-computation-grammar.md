# The reverse-computation grammar of a Turing machine

Let $M$ be a Turing machine with state set $Q$, input alphabet $\Sigma$, tape alphabet $\Gamma$, blank $\sqcup$, transition function $\delta$, start state $q_0$ and accepting state $q_{\mathrm{acc}}$. The grammar in the proof of Proposition 7 has terminal alphabet $\Sigma$, variables $(\Gamma\setminus\Sigma)\cup Q\cup\{S,A,C,B\}$, and start symbol $S$, where $S,A,C,B$ are auxiliary symbols. Its productions are:

- $S\to BAq_{\mathrm{acc}}AC$, $A\to aA$ for each $a\in\Gamma$, and $A\to\varepsilon$. These rules put an accepting configuration between the markers $B$ and $C$.
- For each left transition $\delta(q,a)=(p,b,L)$, include $pcb\to cqa$ for each $c\in\Gamma$. For each right transition $\delta(q,a)=(p,b,R)$, include $bp\to qa$.
- $\sqcup C\to C$, $C\to\varepsilon$, and $Bq_0\to\varepsilon$. These are the cleanup rules; $\varepsilon$ denotes the empty word.

## Depends on

- [Acceptance and configuration notation for a Turing machine](turing-machine-word-acceptance.md)
- [Unrestricted grammar](../context-sensitive-grammars/csgrammar.md)
- [One rewriting step of a grammar](../context-sensitive-grammars/rewrites.md)

## Proof depends on

None (the production list is the construction).

## Sources

- G. Agha and M. Viswanathan, *Theory of Computation*, Illinois CS 373, Fall 2010, [Lecture 19, §1.2, proof of Proposition 7, p. 4](https://courses.grainger.illinois.edu/cs373/fa2010/lectures/notes19.pdf#page=4).
