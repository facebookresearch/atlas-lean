# Typed configuration words

Let $M$ be a deterministic Turing machine with tape alphabet $\Gamma$, state set $Q=Q_1\sqcup Q_2\sqcup Q_3$ and transition table $\Delta$. Transitions go from each state type to the next in the cycle $1\to2\to3\to1$. The base alphabet consists of tape symbols $a$, decorated symbols $a_\delta$, $a^{\delta'}$, $a_\delta^{\delta'}$ for $a\in\Gamma$ and $\delta,\delta'\in\Delta$, head symbols $[q.a]$ for $q\in Q$, $a\in\Gamma$, and a separator $\#$.

A configuration word contains no separator and exactly one head symbol $[q.a]$: the head is in state $q$ reading $a$. The cell the head just left is marked with the incoming transition $\delta$, which wrote the symbol now on that cell. The cell the head is about to enter is marked with the outgoing transition $\delta'$ from $[q.a]$. These are the two neighbors of the head, or one neighbor with both marks when the head turns back. The transitions must agree with the head state, tape symbols and movement indicated; all other cells carry undecorated tape symbols. Thus the encoding requires both a predecessor and a successor. Write $C_i$ for the words whose head state lies in $Q_i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Denis Kuperberg, [“Positive First-order Logic on Words and Graphs”](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §§6.2–6.3 and Remark 6.4, pp. 7:24–7:25.
