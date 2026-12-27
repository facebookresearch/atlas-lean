# Left shifts of origins by a bounded distance

For each integer $k\ge 0$, the *$k$-shift* $S_k$ is the regular resynchronizer without set parameters whose
formula on the input positions is

$$
\gamma_k(x,y)\quad\Longleftrightarrow\quad y\le x\le y+k.
$$

Here $x$ is the old origin and $y$ is the new one. Each output letter may keep its origin or move it up to
$k$ positions to the left, staying within the input. For $k=0$ only unchanged origins are allowed.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §5, paragraph following Theorem 20, p. 58:10, and §5.2, proof of Theorem 24, p. 58:12.
