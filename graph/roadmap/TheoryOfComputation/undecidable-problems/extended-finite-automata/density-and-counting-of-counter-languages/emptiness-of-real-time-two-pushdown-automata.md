# Emptiness is undecidable for real-time deterministic two-pushdown automata with one reversal each

A halting computation of a Turing machine on the blank tape can be checked by one left-to-right pass of a deterministic machine with two pushdowns that each reverse once, so emptiness for that model is as hard as halting.

**Lemma.** It is undecidable, given a one-way real-time deterministic two-pushdown automaton with both stores $1$-reversal-bounded, in the sense of [real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md), whether its language is empty.

## Proof sketch

Let $Z$ be a deterministic Turing machine started on the blank tape, and assume that if $Z$ halts its computation has $2k$ configurations for some $k \ge 2$. Encode a halting computation as the word

$$
w = \mathit{ID}_1 \# \mathit{ID}_3 \# \mathit{ID}_5 \# \cdots \# \mathit{ID}_{2k-1} \,\$\, \mathit{ID}_{2k}^R \# \cdots \# \mathit{ID}_6^R \# \mathit{ID}_4^R \# \mathit{ID}_2^R ,
$$

where the $\mathit{ID}_i$ are the successive configurations of $Z$, written over an alphabet $\Sigma$, and $\mathit{ID}^R$ is the reverse of $\mathit{ID}$.

A machine $M_1$ of the model above accepts exactly the words of this shape that encode a halting computation. On an input $x$ it ends in the accepting state $q_h$ exactly when $x$ has the displayed format, which the finite control detects, $\mathit{ID}_1$ is the initial configuration of $Z$ on the blank tape, $\mathit{ID}_{2k}$ is a halting configuration and $\mathit{ID}_{i+1}$ is the successor of $\mathit{ID}_i$ for every $i$; otherwise it moves to the rejecting state $q_r$.

The two stores carry the comparisons, in two interleaved series. The first store pushes $\mathit{ID}_1, \mathit{ID}_3, \dots, \mathit{ID}_{2k-1}$ while the first half of the input is read; once the marker is passed it pops $\mathit{ID}_{2k-1}^R$ against $\mathit{ID}_{2k}^R$, then $\mathit{ID}_{2k-3}^R$ against $\mathit{ID}_{2k-2}^R$, and so on, which checks the pairs $(\mathit{ID}_{2j-1}, \mathit{ID}_{2j})$. The second store pushes $\mathit{ID}_3, \dots, \mathit{ID}_{2k-1}$, idles while $\mathit{ID}_{2k}^R$ is read, and then pops $\mathit{ID}_{2k-1}^R$ against $\mathit{ID}_{2k-2}^R$, then $\mathit{ID}_{2k-3}^R$ against $\mathit{ID}_{2k-4}^R$, and so on, which checks the pairs $(\mathit{ID}_{2j}, \mathit{ID}_{2j+1})$. Each store therefore pushes and then pops, one reversal each; every move reads one input symbol; and whether a configuration is the successor of its predecessor is decided by the finite control from the window of symbols it compares. The source says that the construction was essentially presented by Baker and Book.

Thus $L(M_1)$ is nonempty exactly when $Z$ halts on the blank tape, and emptiness for the model is undecidable.

## Depends on

- [Real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); numbering of the version arXiv:1903.03018v1: Construction 8 and the sentence after it (page 8), and the sentence before it (page 7), "Next, we describe a construction which was essentially presented in [2].", where [2] (reference list, page 10) is B. Baker and R. Book, "Reversal-bounded multipushdown machines", *Journal of Computer and System Sciences* 8:315–332, 1974, doi:[10.1016/S0022-0000(74)80027-9](https://doi.org/10.1016/S0022-0000(74)80027-9).
