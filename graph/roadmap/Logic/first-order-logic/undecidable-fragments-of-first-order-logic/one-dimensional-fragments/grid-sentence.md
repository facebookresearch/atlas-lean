# The grid sentence

Let $H$ and $V$ be binary relation symbols and $x$, $y$, $z$, $w$ distinct variables. The *grid sentence* is the conjunction $\Gamma := \eta_H \wedge \eta_V \wedge \eta_{Com}$ of the three first-order sentences over the vocabulary $\{H, V\}$, without equality,

$$
\eta_H := \forall x\, \exists y\, H(x, y), \qquad \eta_V := \forall x\, \exists y\, V(x, y),
$$

$$
\eta_{Com} := \forall x\, \forall y\, \forall z\, \forall w\, \bigl( (H(x, y) \wedge V(x, z) \wedge H(z, w)) \to V(y, w) \bigr).
$$

## Remarks

The source's claims beyond the statement above. The source writes its formulas with meta-variables, and two different meta-variables can stand for a single variable of VAR, whereas the variables of VAR themselves are pairwise distinct (Section 2, p. 277).

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: Section 2, p. 277 (meta-variables), and the proof of Proposition C.1, Appendix C, pp. 290–291 (the sentences $\eta_H$, $\eta_V$, $\eta_{Com}$ and $\Gamma$).
