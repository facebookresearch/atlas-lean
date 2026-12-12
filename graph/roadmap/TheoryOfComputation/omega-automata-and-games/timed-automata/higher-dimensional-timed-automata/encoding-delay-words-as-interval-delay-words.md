# Encoding delay words as interval delay words

Let $w=d_0a_1d_1\cdots a_nd_n$ be a delay word over a finite alphabet $\Sigma$, with $d_j\geq 0$. Write $S_a$ for the step from the empty interface that starts a single event labeled $a$, and $T_a$ for the step that terminates that event and returns to the empty interface. For $n\geq 1$ the encoding $i_1(w)$ is the interval delay word

$$
d_0\,S_{a_1}\,0\,T_{a_1}\,d_1\;\cdots\;S_{a_n}\,0\,T_{a_n}\,d_n.
$$

Each event lasts zero time; the delays before, between and after events are unchanged. If $n=0$, the word is a delay $d$ alone and $i_1(d)$ is the class of $d\,\mathrm{id}_{\varnothing}$, with the identity on the empty interface.

## Depends on

- [Delay language of a timed automaton](delay-language-of-a-timed-automaton.md)
- [Interval delay words](interval-delay-words.md)

## Proof depends on

None.

## Sources

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier, [“Higher-Dimensional Timed Automata for Real-Time Concurrency”](https://doi.org/10.1007/978-3-032-16855-9_4), in *Design and Verification of Cyber-Physical Systems: From Theory to Applications*, LNCS 16060, pp. 66–100 (2026); [arXiv:2401.17444v4](https://arxiv.org/abs/2401.17444v4), §6.1, the definition of $i_1$ following Lemma 36 (Figure 11).
