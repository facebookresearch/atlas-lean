# The tiling sentence of a set of tiles

Let the tiles $t : \{R, L, T, B\} \to C$, with edge colours $t_R$, $t_L$, $t_T$ and $t_B$, be those of [the $\mathbb N \times \mathbb N$ tiling problem](grid-tiling-problem.md). Let $\mathbb T$ be a finite set of tiles, let $H$ and $V$ be binary relation symbols, let $P_t$, for $t \in \mathbb T$, be distinct unary relation symbols, and let $\sigma_{\mathbb T} := \{H, V\} \cup \{P_t : t \in \mathbb T\}$. With distinct variables $x$ and $y$, the *tiling sentence* of $\mathbb T$ is the conjunction $\Psi_{\mathbb T} := \psi_H \wedge \psi_V \wedge \psi_{part}$ of the first-order $\sigma_{\mathbb T}$-sentences, without equality,

$$
\psi_H := \forall x\, \forall y \bigwedge_{t, t' \in \mathbb T,\ t_R \neq t'_L} \bigl( (P_t(x) \wedge P_{t'}(y)) \to \neg H(x, y) \bigr),
$$

$$
\psi_V := \forall x\, \forall y \bigwedge_{t, t' \in \mathbb T,\ t_T \neq t'_B} \bigl( (P_t(x) \wedge P_{t'}(y)) \to \neg V(x, y) \bigr),
$$

$$
\psi_{part} := \forall x\, \Bigl( \bigvee_{t \in \mathbb T} P_t(x) \wedge \bigwedge_{t, t' \in \mathbb T,\ t \neq t'} \neg \bigl( P_t(x) \wedge P_{t'}(x) \bigr) \Bigr),
$$

where the conjunctions range over ordered pairs $(t, t')$, an empty conjunction is $\top$ and an empty disjunction is $\bot$. So $\psi_{part}$ holds in a structure exactly when every element of its domain lies in exactly one of the relations $P_t$, $t \in \mathbb T$.

## Remarks

The source states, where $\tau = \{H, V\}$ (p. 290): "Let $\mathbb T$ be a set of tiles. We simulate tiles by unary relation symbols $P_t$ for each $t \in \mathbb T$. We denote the corresponding vocabulary $\tau \cup \{P_t \mid t \in \mathbb T\}$ by $\sigma_{\mathbb T}$. The tiling conditions $(T_H)$ and $(T_V)$ can be expressed by the $\sigma_{\mathbb T}$-sentences $\psi_H := \forall x \forall y \bigwedge_{t, t' \in \mathbb T,\, t_R \neq t'_L} (P_t(x) \wedge P_{t'}(y)) \to \neg H(x, y)$ and $\psi_V := \forall x \forall y \bigwedge_{t, t' \in \mathbb T,\, t_T \neq t'_B} (P_t(x) \wedge P_{t'}(y)) \to \neg V(x, y)$. Let $\Psi_{\mathbb T} := \psi_H \wedge \psi_V \wedge \psi_{part}$, where $\psi_{part}$ is a sentence saying that every element is in exactly one of the relations $P_t$, $t \in \mathbb T$." (proof of Proposition C.1, Appendix C, p. 291). It recalls "Recall that $\bigwedge \emptyset$ is assumed to be always true, while $\bigvee \emptyset$ is always false." (Section 2, p. 277). It gives $\psi_{part}$ only in words; the page adds the sentence above for it, that $\mathbb T$ is finite, as the tiling problem of p. 290 and the next sentences of the proof take it ("for each finite set $\mathbb T$ of tiles", p. 291), and that the variables and the symbols $P_t$ are distinct.

## Depends on

- [The ℕ × ℕ tiling problem](grid-tiling-problem.md)

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: Section 2, p. 277 (empty conjunctions and disjunctions), and the proof of Proposition C.1, Appendix C, pp. 290–291 (the vocabulary $\tau$ and the sentences $\psi_H$, $\psi_V$, $\psi_{part}$ and $\Psi_{\mathbb T}$).
