# One-way origin transducers from dominoes

Let $\Sigma$ index a finite family of dominoes $(u_i,v_i)$ over the finite alphabet $\Gamma$, with distinct
symbols $q_0$ and $\#$ in $\Gamma$. For a nonempty input $\lambda=i_1\cdots i_n$ over $\Sigma$, put

$$
u_\lambda=u_{i_1}\cdots u_{i_n},\qquad
v_\lambda=q_0\#\,v_{i_1}\cdots v_{i_n}.
$$

The following two one-way nondeterministic transducers read tile indices and output letters of $\Gamma$.

- $T_{\mathrm{down}}$ first outputs $q_0\#$ without consuming input, then outputs $v_i$ on each index $i$.
  It accepts after reading all the input. Its output is $v_\lambda$.
- $T_{\mathrm{up}}$ starts in a state that reads each $i$ and writes $u_i$. If it processes the whole input
  this way, it may finish by appending any word over $\Gamma$ to $u_\lambda$ without consuming more input.
  Alternatively, on reading $i$ in the initial state it can output a word $w$ of length at most $|u_i|$ that
  is **not** a prefix of $u_i$, and enter a final state. In that state it may interleave reading any remaining
  indices silently with emitting arbitrary single letters without consuming input. Acceptance requires consuming
  the entire input.

Output on a step that reads $i_j$ has origin $j$. Output without consuming input has as origin the position
of the next unread index, or $n$ when no index remains. In particular the two initial symbols of
$T_{\mathrm{down}}$ have origin $1$.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Domino (Post correspondence problem)](../../../../undecidable-problems/post-correspondence-problem/domino.md)
- [Top word of a sequence of dominoes](../../../../undecidable-problems/post-correspondence-problem/top.md)
- [Bottom word of a domino sequence](../../../../undecidable-problems/post-correspondence-problem/bottom.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §§2.1–2.3, pp. 58:2–58:3, §5.1, Lemma 21 (word notation), p. 58:10, and §5.2, transition diagrams before Example 23, p. 58:11.
