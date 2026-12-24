# Runs of alternating automata on finite words

Fix an alternating automaton with finite state set $S$, finite nonempty alphabet $\Sigma$,
and transition formula $\rho(s,a)$ at state $s$ on letter $a$. A finite run from any state
$s\in S$ on a word is a tree defined recursively on the remaining word:

- On the empty word, the run is a leaf labelled $s$.
- On a word beginning with $a$ and followed by a suffix $w$, the root is labelled $s$ and
  has an indexed family of $k$ children for some $0\le k\le |S|$. Each child is a run on $w$
  from its own label. The labels may repeat, and the bound counts the children, not just
  the distinct labels. The set of their labels must satisfy $\rho(s,a)$.

A node may have no children on nonempty input exactly when the empty label set satisfies
its transition. The run type does not test finality.

## Satisfaction of positive formulas

A set of labels satisfies a positive formula by assigning true exactly to the variables
named by that set, interpreting the constants as true and false and the two connectives
as conjunction and disjunction.

## Related topics

- [Alternating automata on finite words](alternating-automata-on-finite-words.md)
- [Arity bound](arity-le.md) and [depth bound](depth-le.md)
- [End-of-input finality](accepting-iff.md), [existence of an accepting run](exists-accepting-iff.md),
  and [accepted language membership](mem-language-iff.md)

## Sources

- M. Y. Vardi, *An automata-theoretic approach to linear temporal logic*, in *Logics for
  Concurrency: Structure versus Automata*, LNCS 1043, Springer, 1996, pp. 238–266;
  [author's posted version](https://www.cs.rice.edu/~vardi/papers/banff94rj.pdf), §2.5,
  definitions of satisfaction and runs.
