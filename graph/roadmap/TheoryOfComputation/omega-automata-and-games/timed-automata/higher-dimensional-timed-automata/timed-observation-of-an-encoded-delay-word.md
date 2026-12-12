# Timed observation of an encoded delay word

Let $w=d_0a_1d_1\cdots a_nd_n$ be a finite delay word, with $n\geq 0$. Put $t_j=d_0+\cdots+d_{j-1}$ for $1\leq j\leq n$ and $D=d_0+\cdots+d_n$. The timed interval pomset represented by the interval delay word $i_1(w)$ is the image of the timestamped word $(a_1,t_1)\cdots(a_n,t_n)\,D$ under the timed-word embedding of Figure 11 of the source.

Concretely, its events are $x_1,\ldots,x_n$, with $x_j$ labeled $a_j$ and occupying the interval $[t_j,t_j]$. Precedence is the order of the indices, the event-order relation and both interfaces are empty, and the total duration is $D$. This description includes simultaneous letters in their word order and the event-free observation of a delay $D$.

## Depends on

- [Encoding delay words as interval delay words](encoding-delay-words-as-interval-delay-words.md)
- [Higher-dimensional timed automata and their languages](higher-dimensional-timed-automata-and-their-lang.md)

## Proof depends on

None.

## Sources

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier, [“Higher-Dimensional Timed Automata for Real-Time Concurrency”](https://doi.org/10.1007/978-3-032-16855-9_4), in *Design and Verification of Cyber-Physical Systems: From Theory to Applications*, LNCS 16060, pp. 66–100 (2026); [arXiv:2401.17444v4](https://arxiv.org/abs/2401.17444v4), §2, Lemma 7 (timestamps and final duration); §§6.1 and 6.3, Figure 11, the definition of $i_3$ and Lemma 44 (the commuting embeddings).
