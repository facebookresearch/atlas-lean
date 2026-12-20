# Action moves in the HDTA translation

Let $A$ be a timed automaton with clock set $C$, let $q_1,q_2$ be locations, let $v_1,v_2:C\to\mathbb R_{\geq 0}$ be valuations, and let $a$ be a letter. There is an $a$-action move from $(q_1,v_1)$ to $(q_2,v_2)$ in $A$ if and only if $H(A)$ has a pair of consecutive moves

$$
(q_1,v'_1)\xrightarrow{S_a}(e,v')\xrightarrow{T_a}(q_2,v'_2)
$$

for some edge cell $e$ and valuations on $C\sqcup\{c_T\}$ satisfying

$$
v'_1|_C=v'|_C=v_1,\qquad v'_2|_C=v_2,\qquad v'_1(c_T)\geq 0,\qquad v'(c_T)=v'_2(c_T)=0.
$$

Here $S_a$ starts the event labeled $a$ and $T_a$ terminates it. The observable content of the pair, as an interval delay word, is $i_1(a)$, the encoding of the original action label.

## Depends on

- [Translation of a timed automaton to an HDTA](translation-of-a-timed-automaton-to-an-hdta.md)
- [Encoding delay words as interval delay words](encoding-delay-words-as-interval-delay-words.md)

## Proof depends on

None.

## Sources

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier, [“Higher-Dimensional Timed Automata for Real-Time Concurrency”](https://doi.org/10.1007/978-3-032-16855-9_4), in *Design and Verification of Cyber-Physical Systems: From Theory to Applications*, LNCS 16060, pp. 66–100 (2026); [arXiv:2401.17444v4](https://arxiv.org/abs/2401.17444v4), §8, Lemma 53 and its proof from the construction of $H(A)$.
