# Matching domino prefixes follow the blank-tape computation

Let $M$ be a deterministic Turing machine with finite state set $Q$, initial state $q_0$, tape
alphabet $A$ with blank $B$, and a separator $\#$ outside $Q$ and $A$. Use disjoint symbols for
states and tape letters. Encode a configuration by its tape segment with the state immediately
before the scanned letter, followed by $\#$. Let $H$ be the finite or infinite word encoding the
computation on blank input, beginning with $q_0\#$; intermediate configurations introduce
boundary blanks as the tape expands.

Use the following finite set of tiles (pairs of words), indexed by a finite alphabet $I$:

- Copy tiles $(a,a)$ for $a\in A\cup\{\#\}$, and right expansion tiles $(q\#,qB\#)$ for
  $q\in Q$.
- For a transition in state $p$ reading $a$, writing $b$, entering $q$ and moving right, the
  tile $(pa,bq)$.
- For such a transition moving left instead, the tiles $(cpa,qcb)$ for $c\in A$, and the left
  expansion tile $(\#pa,\#qBb)$.

For an index word $\lambda=i_1\cdots i_n$, let $U_\lambda=u_{i_1}\cdots u_{i_n}$ and
$V_\lambda=q_0\#v_{i_1}\cdots v_{i_n}$, where $(u_i,v_i)$ is tile $i$. The initial $q_0\#$ is
not itself a tile. If $U_\lambda$ is a prefix of $V_\lambda$, then $V_\lambda$ is a prefix of
$H$. Copy tiles reproduce the unchanged tape symbols, while a transition tile implements the
local change at the head.

## Depends on

- [The machine of a single-tape code](../../../../turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5.1, Lemma 21; full version, Appendix A.6 (construction of the tiles).
