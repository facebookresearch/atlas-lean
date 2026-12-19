# Final-state halting for a write-and-move machine

A deterministic machine has a finite state set $Q$, start state $q_0\in Q$, final states $F\subseteq Q$, and a finite tape alphabet $\Gamma$ with blank $\beta$. Its single tape has one cell for each integer. Its transition table is a total function on nonfinal states:

$$
\delta:(Q\setminus F)\times\Gamma\longrightarrow Q\times\Gamma\times\{L,R\}.
$$

The head starts at cell zero. The input specifies an initial tape $T:\mathbb Z\to\Gamma$ by giving the symbols on a finite interval containing zero; all other cells are blank. The all-blank tape is allowed. If the head reads $a$ in state $q\notin F$ and $\delta(q,a)=(q',b,d)$, the machine writes $b$ at the scanned cell, enters $q'$ and moves one cell in direction $d$ in the same step. It halts if its state belongs to $F$ initially or after finitely many steps.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Cairns, [Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three](https://doi.org/10.1137/16M1091964), *SIAM Journal on Discrete Mathematics* 32 (2018), 2636–2666; [arXiv:1508.00161v2](https://arxiv.org/abs/1508.00161v2), §3.1 (machine, initial tape and halting), §§3.2.1 and 3.2.4 (finite state encoding and the interval containing zero and all nonblank cells).
