# Separating words that differ near the start

Let $\Sigma$ be a finite nonempty alphabet and let $w,x\in\Sigma^n$ be words of the same length $n$. Suppose their letters differ at position $d$, where positions start at $1$ and $1\le d\le n$. Then $\operatorname{sep}(w,x)\le d+2$. More precisely, if $t$ is the length-$d$ prefix of $w$, a deterministic finite automaton with $d+2$ states recognizes $t\Sigma^*$, the language of words beginning with $t$. It accepts $w$ and rejects $x$.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, [“Remarks on Separating Words”](https://doi.org/10.1007/978-3-642-22600-7_12), DCFS 2011, pp. 147–157; [author version](https://arxiv.org/abs/1103.4513v1), §4.1, Proposition 4 and its prefix-language construction.
