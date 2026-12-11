# Concurrent stochastic lossy channel arena

A single unbounded FIFO channel holds a word $\mu$ over a finite message alphabet $M$. Write $\varepsilon$ for the empty word. A channel operation either leaves $\mu$ unchanged, sends $m\in M$ by replacing $\mu$ with $m\mu$, or receives $m$ by replacing $wm$ with $w$. Receiving $m$ is undefined on a word not ending in $m$. Write $O_M$ for these partial operations.

An arena has players $1,\ldots,n$, a finite set $L$ of control locations with initial location $\ell_0$, and pairwise disjoint finite action sets $A_i$, one for each player. Its transition table assigns to a location $\ell$ and a joint action $a\in\prod_i A_i$ a probability distribution $T(\ell,a)$ on $L\times O_M$. A state is a pair $(\ell,\mu)$, initially $(\ell_0,\varepsilon)$.

The players choose their actions simultaneously. At $(\ell,\mu)$ an action $a_i$ is allowed only if, for **every** choice of the other players' actions, each operation in a positive-probability outcome of the resulting table entry is defined on $\mu$; all actions meeting this condition are allowed. The table supplies the next location and operation. After that operation, each message still in the channel is independently deleted with a fixed probability $\lambda\in(0,1)$, preserving the order of the survivors.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Stan, M. Najib, A. W. Lin and P. A. Abdulla, [*Concurrent Stochastic Lossy Channel Games*](https://doi.org/10.4230/LIPIcs.CSL.2024.46), CSL 2024, §§3.1–3.5, Definitions 5–7 and the description preceding Definition 9. For finiteness of the control locations, see §5.1, proof of Proposition 20(3), p. 46:11: the states with empty channel, one per location, form the finite attractor.
