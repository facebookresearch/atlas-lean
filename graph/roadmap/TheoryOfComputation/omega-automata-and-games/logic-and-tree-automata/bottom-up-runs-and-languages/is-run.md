# Run on a ranked ground term

Let $A = (Q, \mathcal{F}, Q_f, \Delta)$ be a [bottom-up finite tree automaton](../bottom-up-finite-tree-automata.md)
and $t$ a ground term over $\mathcal{F}$. A *run* on $t$ assigns a state $r(p) \in Q$ to each
[position](ground-tree-position.md) $p$ of $t$. At every $p$ labelled by an $n$-ary symbol $f$,
the ordered states of its children and its own state must give a rule in $\Delta$:

$$
f\bigl((r(pi))_{0 \le i < n}\bigr) \to r(p).
$$

Here $pi$ denotes the path obtained by appending the child index $i$ to $p$. At a leaf the
required rule is $f() \to r(p)$. The root obeys the same rule condition; its state need not be final.

## Sources

- H. Comon et al., *Tree Automata Techniques and Applications*, 2008, <https://inria.hal.science/hal-03367725>, Section 1.1 (not read; unverified).
