# Two-counter machines with designated final states

A two-counter machine $M=(Q,q_0,F,T)$ has finite control states $Q$, an initial state $q_0\in Q$, a set $F\subseteq Q$ of final states, and a finite transition relation $T$. A configuration $(q,k_1,k_2)$ records the state and two counters in $\mathbb N=\{0,1,\ldots\}$. A transition $(q,a,q')$ goes from $q$ to $q'$ and operates on a specified counter $i\in\{1,2\}$:

- $a=\operatorname{inc}(i)$ adds one to counter $i$.
- $a=\operatorname{dec}(i)$ is enabled only when counter $i$ is positive and subtracts one from it.
- $a=0(i)$ is enabled only when counter $i$ is zero and changes neither counter.

The other counter is unchanged in every case. Write $c\Rightarrow_M^* c'$ when a finite sequence of enabled transitions, possibly empty, takes configuration $c$ to $c'$. The machine **accepts** if $(q_0,0,0)\Rightarrow_M^*(f,0,0)$ for some $f\in F$. Merely visiting a final state with a nonzero counter does not meet this condition.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §6, p. 113, the transition relation and acceptance convention immediately before Lemma 9.
