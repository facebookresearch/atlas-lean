# Undecidability of HDTA language inclusion

There is no algorithm that, given two finite higher-dimensional timed automata $A_1,A_2$ over a common finite alphabet, always decides whether

$$
\mathcal L(A_1)\subseteq\mathcal L(A_2).
$$

Both automata are input, with no dimension bound imposed. Their languages consist of the timed interval pomsets observed along finite accepting paths: inclusion compares the timing information as well as the events and their orders.

## Proof sketch

The source reduces ordinary timed-automaton inclusion to this problem. For timed automata $B_1,B_2$, the language of each translation $H(B_i)$, presented as interval delay words, is the image of its delay language under the same injection $i_1$. In the timed interval pomset presentation these images retain the ordered action labels, their timestamps, and the total duration, by the commuting embeddings of Lemma 44. Thus $L(B_1)\subseteq L(B_2)$ holds exactly when $\mathcal L(H(B_1))\subseteq\mathcal L(H(B_2))$ holds.

## Depends on

- [Higher-dimensional timed automata and their languages](higher-dimensional-timed-automata-and-their-lang.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Language of the HDTA translation](language-of-the-hdta-translation.md)
- [Injectivity of the delay-word encoding](injectivity-of-the-delay-word-encoding.md)
- [Timed observation of an encoded delay word](timed-observation-of-an-encoded-delay-word.md)
- [The finite-trace lower bound in the delay-word model](finite-trace-lower-bound-for-delay-inclusion.md)

## Sources

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier, [“Higher-Dimensional Timed Automata for Real-Time Concurrency”](https://doi.org/10.1007/978-3-032-16855-9_4), in *Design and Verification of Cyber-Physical Systems: From Theory to Applications*, LNCS 16060, pp. 66–100 (2026); [arXiv:2401.17444v4](https://arxiv.org/abs/2401.17444v4), §6.3, Figure 11 and Lemma 44, §7, Definition 48 and Remark 49, and §8, Theorem 55 and Corollary 56.
