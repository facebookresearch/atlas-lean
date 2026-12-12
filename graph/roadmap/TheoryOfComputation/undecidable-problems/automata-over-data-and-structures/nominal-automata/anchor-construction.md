# The anchor construction for nominal automata

Let $A=(\Sigma,Q,I,F,\delta)$ be a nondeterministic nominal automaton over equality atoms.
For each $q\in Q$, introduce two distinct letters $u_q$ and $v_q$ and a new state $s_q$.
Each family is a disjoint copy of $Q$, with permutations acting on the index $q$.
Both automata below use the alphabet $\Gamma=\Sigma\sqcup\{u_q:q\in Q\}\sqcup\{v_q:q\in Q\}$.

- In $A_{\mathrm{anc}}$, the states are $Q\sqcup\{s_q:q\in Q\}$. The initial states are
  $I\cup\{s_q:q\in Q\}$ and the final states are $F$. Keep all transitions in $\delta$;
  for each $q$, add exactly the transitions $s_q\xrightarrow{u_q}s_q$ and $s_q\xrightarrow{v_q}q$.
- In $A_{\top}$, add one new state $\top$ fixed by every permutation. Its initial states are
  $\{\top\}\cup\{s_q:q\in Q\}$ and its final states are $F\cup\{\top\}$. Keep all transitions
  of $A_{\mathrm{anc}}$ and add exactly the loops $\top\xrightarrow{a}\top$ for $a\in\Sigma$.

Here $s_q$ and $u_q$ denote the source's underlined state and letter, and $v_q$ its plain state-indexed letter.
The construction is effective on finite descriptions: its operations range over orbit-finite sets.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)

## Proof depends on

None.

## Sources

- Joshua Moerman and Matteo Sammartino, [“Residuality and learning for nondeterministic nominal automata”](https://arxiv.org/pdf/1910.11666v7#page=16), *Logical Methods in Computer Science* 18(1):29 (2022), Construction 5.2, p. 29:16.
