# Tag systems

A *tag system* over a finite alphabet $\Gamma$ consists of a deletion number $p \ge 1$ and, for each symbol $a \in \Gamma$, an appendant $\alpha(a) \in \Gamma^*$. Its configurations are words $w \in \Gamma^*$. One step acts on $w$ as follows: if $w = a u$ with $|w| \ge p$, it deletes the first $p$ symbols of $w$ and appends the appendant $\alpha(a)$ of the first one; if $|w| < p$, there is no step. A missing step is distinct from a step producing the empty word. With deletion number $2$ the step is $a b u \mapsto u\, \alpha(a)$.

## Related topics

- [Cyclic tag systems](cyclic-tag-systems.md)

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* 15(1):1–40, 2004: Section 2.1, p. 4 (tag systems, after E. Post, with footnote 2 on deleting $p$ symbols).
