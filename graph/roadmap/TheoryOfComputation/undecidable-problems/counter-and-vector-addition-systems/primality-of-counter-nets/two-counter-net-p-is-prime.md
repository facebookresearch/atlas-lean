# The two-counter net $\mathcal P$ is prime

The [two-counter net $\mathcal P$](prime-two-counter-net.md) is
[prime](prime-and-dimension-minimal-counter-nets.md): its language is not the intersection of
the languages of finitely many counter nets of dimension at most $1$.

## Depends on

- [Counter nets](counter-nets.md)
- [A two-counter net that assigns each block of a's to one counter](prime-two-counter-net.md)
- [Prime and dimension-minimal counter nets](prime-and-dimension-minimal-counter-nets.md)

## Proof depends on

- [A $\ge0$ or $>0$ cycle on one letter contains a pumpable simple cycle](non-negative-cycles-contain-pumpable-simple-cycles.md):
  pumping cycles inside the blocks of accepting runs.
- [Pumping a one-letter run of a one-counter net by multiples of $|Q|!$](pumping-one-letter-runs-by-multiples-of-the-state-factorial.md):
  lengthening blocks of accepted words by multiples of one factorial.

Its proof also uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links the good and bad
segments of a supposed decomposition of $\mathcal P$ into one-counter nets
$\mathcal V_1,\dots,\mathcal V_k$ (Definition 2, p. 9); Lemma 4, which pumps a bad segment
together with the $b$ and $c$ blocks by positive multiples of $\alpha$, the factorial of the
largest number of states of the $\mathcal V_j$ (p. 10); and Lemma 5, by which one of any two
segments is bad in a given $\mathcal V_j$ (pp. 10–12). It then derives the contradiction of Section 4.4
(pp. 12–13).

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering and pages are used: Theorem 1, p. 6, and its proof, Section 4, pp. 7–13, with the proof of Lemma 1 in Appendix A.2, pp. 20–21.
