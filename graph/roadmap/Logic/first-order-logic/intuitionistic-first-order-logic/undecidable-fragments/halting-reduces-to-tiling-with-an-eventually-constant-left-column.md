# Halting reduces to tiling with an eventually constant left column

A *Turing machine* is a tuple $M = \langle \Sigma, Q, q_0, q_1, \delta \rangle$ where $\Sigma$ is a finite alphabet containing a blank symbol $\square$ and an end marker $\#$, $Q$ is a finite set of states with an initial state $q_0$ and a halting state $q_1$, and $\delta \colon Q \times \Sigma \to Q \times \Sigma \times \{L, S, R\}$ is a program, written $\delta \colon qs \mapsto q's'\Delta$, such that $s = \#$ if and only if $s' = \#$, $\Delta \ne L$ whenever $s = \#$, and $q' = q_1$, $s' = s$ and $\Delta = S$ whenever $q = q_1$. A *configuration* is an infinite word $vqv'$ with $q \in Q$ and $vv' = a_0 a_1 a_2 \dots$ a word over $\Sigma$ with $a_i = \square$ for all large $i$ and $a_i = \#$ exactly when $i = 0$: the tape holds $vv'$, the state is $q$, and the head scans the cell of the first letter of $v'$. The instruction $qs \mapsto q's'\Delta$ applies when the state is $q$ and the scanned letter is $s$; it writes $s'$, enters $q'$, and moves the head one cell left, one cell right, or not at all as $\Delta$ is $L$, $R$ or $S$. The *computation of $M$ on the blank tape* is the sequence $C_0, C_1, C_2, \dots$ with $C_0 = q_0\#\square\square\dots$ and $C_{k+1}$ obtained from $C_k$ by its applicable instruction, and $M$ *halts on the blank tape* when some $C_k$ has state $q_1$; machines are taken to halt scanning the cell that holds $\#$.

The tile set $T_M$ uses as colours the letters of $\Sigma$, the two-letter words $qs$ with $q \in Q$ and $s \in \Sigma$, and three new symbols $\otimes$, $*$ and $**$. Listing each tile type $t$ as $(L(t), R(t), U(t), D(t))$, the colours of its left, right, top and bottom edges as in [Tiling with a fixed origin and an eventually constant left column](tiling-with-a-fixed-origin-and-an-eventually-constant-left-column.md), $T_M$ consists of
- $t_0 = (\otimes, **, q_0\#, \otimes)$ and $t^{**}_\square = (**, **, \square, \otimes)$;
- $t^*_s = (*, *, s, s)$ for each $s \in \Sigma \setminus \{\#\}$, and $t^*_\# = (\otimes, *, \#, \#)$;
- for each $q \in Q$ and $s \in \Sigma$ with $\delta \colon qs \mapsto q's'S$: $t_{qs} = (*, *, q's', qs)$ if $s \ne \#$, and $t_{q\#} = (\otimes, *, q'\#, q\#)$;
- for each $q \in Q$ and $s \in \Sigma$ with $\delta \colon qs \mapsto q's'R$: $t_{qs} = (*, qs, s', qs)$ if $s \ne \#$, $t_{q\#} = (\otimes, q\#, \#, q\#)$, and $t^a_{qs} = (qs, *, q'a, a)$ for each $a \in \Sigma \setminus \{\#\}$;
- for each $q \in Q$ and $s \in \Sigma$ with $\delta \colon qs \mapsto q's'L$: $t_{qs} = (qs, *, s', qs)$, $t^a_{qs} = (*, qs, q'a, a)$ for each $a \in \Sigma \setminus \{\#\}$, and $t^\#_{qs} = (\otimes, qs, q'\#, \#)$.

Its distinguished tile types are $t_0$ and $t_1 = t_{q_1\#}$.

Then $M$ halts on the blank tape if and only if there exists a $T_M$-tiling satisfying (T1), (T2), (T3) and (T4) in the sense of [Tiling with a fixed origin and an eventually constant left column](tiling-with-a-fixed-origin-and-an-eventually-constant-left-column.md).

## Depends on

- [Tiling with a fixed origin and an eventually constant left column](tiling-with-a-fixed-origin-and-an-eventually-constant-left-column.md)

## Proof depends on

None.

## Expansion

- Prove that there is a unique $T_M$-tiling $f$ satisfying (T1), (T2) and (T3) (Rybakov, 2025, arXiv:2505.00531v2, Lemma 10.1).
- Prove that for every $k \in \mathbb{N}$ the $k$th configuration $C_k$ of the computation of $M$ on the blank tape is the sequence of top colours $U(f(0,k))\,U(f(1,k))\,U(f(2,k))\dots$ of the unique $T_M$-tiling $f$ satisfying (T1), (T2) and (T3) (Rybakov, 2025, arXiv:2505.00531v2, Lemma 10.1).
