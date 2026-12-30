# Padded halting histories with alternate step checks

Let $Z$ be a deterministic Turing machine with one tape, infinite to the right and initially blank. It never writes the blank $B$. Write $q_0$ for the initial state and $f$ for the unique halting state. Assume that if $Z$ halts, it takes at least two steps.

**Definition.** A configuration word records the tape from the left end, with the state symbol immediately before the scanned symbol. Pad on the right with blanks to a common width. Use two distinct separators $\#$ and $\diamond$ outside the state and tape alphabets. Write $\Sigma$ for the alphabet of configuration words and separators, and $D^R$ for the reversal of a word $D$.

The two languages $H_{\mathrm{odd}}(Z)$ and $H_{\mathrm{even}}(Z)$ over $\Sigma$ both require a word of the form

$$
D_1\#D_3\#\cdots\#D_{2k-1}\diamond D_{2k}^R\#\cdots\#D_2^R,
\qquad k\ge 2.
$$

All $2k$ configuration words must have the same length. The first, $D_1$, is the initial configuration $q_0 B\cdots B$. The last, $D_{2k}$, has state $f$ and contains no blank. For $1\le i<2k$, write $D_i\Rightarrow_Z D_{i+1}$ when one step of $Z$ takes the represented configuration to the next one.

- $H_{\mathrm{odd}}(Z)$ requires this step for every odd $i$ in that range.
- $H_{\mathrm{even}}(Z)$ requires it for every even $i$ in that range.

The *valid padded histories* are the words in $H_{\mathrm{odd}}(Z)\cap H_{\mathrm{even}}(Z)$.

## Depends on

- [Halting on an input](../../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)

## Proof depends on

None.

## Expansion

Specify the one-sided tape model underlying the configuration words, including the left boundary and the relation between a padded word and the tape with blanks beyond it. A precise boundary convention for the reduction still needs a source.

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, *On counting functions and slenderness of languages*, Theoretical Computer Science 777 (2019), 356–378; [arXiv:1903.03504v1](https://arxiv.org/pdf/1903.03504v1), §6, proofs of Theorem 27, p. 17 (machine and ordering), and Theorem 29, p. 18 (padding, endpoints and the two languages denoted there by $L_1,L_2$).
- J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter Languages*, International Journal of Foundations of Computer Science 29 (2018), 233–250; [arXiv:1903.03001v1](https://arxiv.org/pdf/1903.03001v1), §3, p. 7, discussion of invalid successors before Lemma 1 (the state symbol precedes the scanned symbol). Only the configuration convention is used here.
