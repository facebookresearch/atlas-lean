# Language of the HDTA translation

Let $A$ be a timed automaton with initial and accepting locations over a finite alphabet. Write $L(A)$ for the delay words labeling its finite accepting paths, with zero delays permitted and the final delay retained. Present the language of the translated higher-dimensional timed automaton $H(A)$ as interval delay words. Then

$$
L(H(A))=\{\,i_1(w)\mid w\in L(A)\,\},
$$

where $i_1$ encodes each letter as its start and termination with zero intervening delay. In particular the equality includes delay-only words, whose encoding uses the identity on the empty interface.

## Proof sketch

The source proves the equality by induction on paths: a delayed action corresponds to a delayed start–termination pair, the encoding respects concatenation, and the translation keeps the initial and accepting locations.

## Depends on

- [Translation of a timed automaton to an HDTA](translation-of-a-timed-automaton-to-an-hdta.md)
- [Encoding delay words as interval delay words](encoding-delay-words-as-interval-delay-words.md)

## Proof depends on

- [Delayed single-action paths in the HDTA translation](delayed-action-paths-in-the-hdta-translation.md)
- [Encoding preserves delay-word concatenation](encoding-preserves-delay-word-concatenation.md)

## Sources

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier, [“Higher-Dimensional Timed Automata for Real-Time Concurrency”](https://doi.org/10.1007/978-3-032-16855-9_4), in *Design and Verification of Cyber-Physical Systems: From Theory to Applications*, LNCS 16060, pp. 66–100 (2026); [arXiv:2401.17444v4](https://arxiv.org/abs/2401.17444v4), §7, Definition 48 and Remark 49 (languages as interval delay words), and §8, Theorem 55 and its proof.
