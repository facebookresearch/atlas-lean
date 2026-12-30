# Equal-length binary words that require more than $m$ states

For an integer $m\ge 1$, let $L_m=\operatorname{lcm}(1,\ldots,m)$. Consider the two binary words

$$
w=0^{m-1}1^{m-1+L_m},\qquad x=0^{m-1+L_m}1^{m-1},
$$

where an exponent counts repetitions and zero repetitions give the empty word. These distinct
words have length $2(m-1)+L_m$. Their separation number satisfies
$\operatorname{sep}(w,x)>m$: no complete deterministic finite automaton with at most $m$ states
accepts $w$ and rejects $x$.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)

## Proof depends on

- [Repeating one letter in a finite automaton](repeated-letter.md)

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating words*,
  DCFS 2011, LNCS 6808, pp. 147–157, author version arXiv:1103.4513v1, §4, Theorem 1 (p. 4).
