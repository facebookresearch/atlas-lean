# Blind alternating automata recognize the copy language

Over the alphabet $\{0, 1, 2\}$, let

$$\mathrm{TWIN} = \{\, w\,2\,w \ :\ w \in \{0,1\}^* \,\}.$$

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** Some [blind alternating
finite automaton](blind-alternating-finite-automata.md) has [language](language-2.md) $\mathrm{TWIN}$: there is a BAFA $B$ such
that a word $u$ over $\{0,1,2\}$ is [accepted with some certificate](accepts-with-certificate.md) by $B$ exactly
when $u \in \mathrm{TWIN}$ (Corollary 3.4).

The certificate is a single word fixed in advance, read left to right on a one-way tape whose
head may stay or advance one cell at each step, while the input head advances at every step;
acceptance asks that every branch accept for one and the same certificate. On an input $w_1 2
w_2$ with $w_1, w_2 \in \{0,1\}^*$, and with a certificate $c \in \{0,1\}^*$, the automaton
splits universally into two branches, the first comparing $w_1$ with $c$ and the second
comparing $w_2$ with $c$; inputs not of that shape are rejected deterministically. For $w_1 =
w_2$ the certificate $c = w_1$ makes both branches accept, and for $w_1 \ne w_2$ no certificate
does.

The source gives the two-branch construction above. It also derives the result from a
realtime finite-state probabilistic verifier for the copy language with a linear certificate,
which accepts every member with probability one and every non-member with probability at most
two thirds — Say and Yakaryılmaz, "Finite state verifiers with constant randomness",
*Logical Methods in Computer Science* 10(3), 2014, the source's reference [30] — together with
its Lemma 3.3, which turns such a verifier into a blind alternating machine.

## Depends on

- [Blind alternating finite automata](blind-alternating-finite-automata.md)
- [BAFA acceptance with a certificate](accepts-with-certificate.md)
- [Language of a BAFA](language-2.md)

## Proof depends on

None.

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Corollary 3.4 with its proof, and Lemma 3.3 with the source's reference [30] for the
  derivation from probabilistic verifiers.
