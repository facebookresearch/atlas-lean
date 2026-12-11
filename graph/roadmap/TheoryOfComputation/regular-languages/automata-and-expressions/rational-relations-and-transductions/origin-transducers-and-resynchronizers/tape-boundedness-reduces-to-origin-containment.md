# Tape boundedness reduces to containment of the lower transducer in the upper

From a deterministic Turing machine $M$, form its computation-history dominoes $(u_i,v_i)$. The
following one-way transducers read nonempty words of tile indices and output words over the tape
symbols, states and separator:

- $T_{\mathrm{down}}$ emits $q_0\#$ initially, then $v_i$ on each index $i$.
- $T_{\mathrm{up}}$ normally emits $u_i$ on $i$ and may append an arbitrary suffix after the
  input. Alternatively, on some $i$ it may emit a word of length at most $|u_i|$ that is **not a
  prefix** of $u_i$. From that mismatch onward it may consume the remaining indices and emit
  arbitrary output.

Ignoring origins, every input–output pair of $T_{\mathrm{down}}$ is also a pair of
$T_{\mathrm{up}}$, whether or not $M$ uses bounded tape. With origins, however,

$$
T_{\mathrm{down}}\preceq T_{\mathrm{up}}
\quad\Longleftrightarrow\quad M\in\mathrm{BoundTape}.
$$

Here $\preceq$ asks for one bounded regular resynchronizer from the upper origins to the lower
origins, and $M\in\mathrm{BoundTape}$ means that the number of distinct tape cells visited in
its entire empty-input run has a finite bound. If $M$ uses at most $K$ cells, shifting each
upper origin $x$ left to a lower origin $y$ with $y\le x\le y+K+2$ suffices. On a matching
domino prefix the upper output lags by one encoded configuration; at a mismatch its
arbitrary-output branch can catch up. If $M$ uses unbounded tape, prefixes encoding arbitrarily
long configurations force the upper transducer to follow the matching tiles to produce the lower
output. Arbitrarily many distinct upper origins then traverse one input position. No uniform
traversal bound works.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [The machine of a single-tape code](../../../../turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)
- [Matching domino prefixes follow the blank-tape computation](domino-prefixes-of-a-computation-history.md)

## Proof depends on

- [Uniform traversal characterizes containment up to bounded regular resynchronization](uniform-traversal-characterizes-regular-resynchronizability.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5.2, construction of the transducers and Theorem 24.
