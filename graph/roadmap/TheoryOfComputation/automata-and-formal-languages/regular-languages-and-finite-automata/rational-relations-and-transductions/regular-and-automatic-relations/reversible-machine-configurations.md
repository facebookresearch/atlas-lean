# Reversible Turing machines and their configuration graphs

Fix a deterministic Turing machine $T$ with finite state set $Q$, initial state $q_0$, final
states $F \subseteq Q$, finite tape alphabet $\Gamma$ and a separate blank $\bot$. Its partial
transition table takes a nonfinal state and the symbol under the head (possibly $\bot$) to a
new state, a symbol in $\Gamma$ to write and a move one cell left or right.

A configuration is a word $u(x,q)v$, where $u,v \in \Gamma^*$, $q \in Q$ and the single
marked letter $(x,q)$ records the head position and state. Here $x \in \Gamma$, or $x = \bot$
and $v$ is empty. The tape continues with blanks to the right. Write $C_T$ for the language
of all such words, and $c_0 = (\bot,q_0)$ for the initial word on empty input. The
configuration graph has vertex set $C_T$ and an edge $c \to d$ for each legal single step of
$T$. Write $\mathrm{Reach}_T$ for the words reached from $c_0$ in zero or more steps.

The machine is *reversible* if each configuration has at most one predecessor. A reversible
machine is *well-founded* if $c_0$ has no predecessor and there is no infinite sequence
$c_1,c_2,\ldots$ with $c_{i+1} \to c_i$ for all $i \ge 1$. These conditions apply to the
whole graph, not just the run from $c_0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §4.1, p. 7 (machine, configuration words, reversibility, well-foundedness and reachability).
