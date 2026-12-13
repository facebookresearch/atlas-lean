# The grid sentence

Let $H$ and $V$ be binary relation symbols and $x$, $y$, $z$, $w$ distinct variables. The *grid sentence* is the conjunction $\Gamma := \eta_H \wedge \eta_V \wedge \eta_{Com}$ of the three first-order sentences over the vocabulary $\{H, V\}$, without equality,

$$
\eta_H := \forall x\, \exists y\, H(x, y), \qquad \eta_V := \forall x\, \exists y\, V(x, y),
$$

$$
\eta_{Com} := \forall x\, \forall y\, \forall z\, \forall w\, \bigl( (H(x, y) \wedge V(x, z) \wedge H(z, w)) \to V(y, w) \bigr).
$$

A structure $\mathfrak M$ with domain $M$ satisfies $\Gamma$ exactly when every $a \in M$ has some $b \in M$ with $(a, b) \in H^{\mathfrak M}$ and some $c \in M$ with $(a, c) \in V^{\mathfrak M}$, and $(b, d) \in V^{\mathfrak M}$ for all $a, b, c, d \in M$ with $(a, b) \in H^{\mathfrak M}$, $(a, c) \in V^{\mathfrak M}$ and $(c, d) \in H^{\mathfrak M}$.

## Remarks

The source states: "Let $\tau = \{H, V\}$ be a vocabulary, where $H$ and $V$ are binary relation symbols. [...] Let $\Gamma$ be the conjunction of the three $\tau$-sentences $\eta_H := \forall x \exists y\, H(x, y)$, $\eta_V := \forall x \exists y\, V(x, y)$, and $\eta_{Com} := \forall x \forall y \forall z \forall w \bigl( (H(x, y) \wedge V(x, z) \wedge H(z, w)) \to V(y, w) \bigr)$." (proof of Proposition C.1, Appendix C, pp. 290–291). It writes formulas with meta-variables, of which it says "Note that for example the meta-variables $y_1$ and $y_2$ may denote the same variable in VAR, while the variables $x_1, x_2 \in$ VAR of course simply *are* different variables." (Section 2, p. 277); the page adds that $x$, $y$, $z$, $w$ are distinct.

## Depends on

None.

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: Section 2, p. 277 (meta-variables), and the proof of Proposition C.1, Appendix C, pp. 290–291 (the sentences $\eta_H$, $\eta_V$, $\eta_{Com}$ and $\Gamma$).
