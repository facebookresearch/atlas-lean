# Repeating one letter in a finite automaton

Let $m\ge 1$ be an integer and put $L_m=\operatorname{lcm}(1,\ldots,m)$. In a complete
deterministic automaton with $m$ states, fix any state $q$ and any input letter $a$. The state
reached from $q$ after reading $a^{m-1}$ is the same as after reading $a^{m-1+L_m}$. Here
$a^r$ denotes $r$ copies of $a$, with $a^0$ the empty word.

## Depends on

- [Deterministic automata on words](../../regular-languages-and-finite-automata/dfa.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating words*,
  DCFS 2011, LNCS 6808, pp. 147–157, author version arXiv:1103.4513v1, §4, proof of Theorem 1
  (p. 4), the equality for an arbitrary starting state and letter.
