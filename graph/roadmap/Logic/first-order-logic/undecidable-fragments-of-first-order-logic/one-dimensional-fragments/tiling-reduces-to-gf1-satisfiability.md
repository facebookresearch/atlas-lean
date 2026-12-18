# The ℕ × ℕ tiling problem reduces to satisfiability of GF₁

Let the tiles, the $\mathbb T$-tilings of $\mathbb N \times \mathbb N$ and the $\mathbb N \times \mathbb N$ tiling problem be those of [the ℕ × ℕ tiling problem](grid-tiling-problem.md), and let the vocabulary $\sigma_{\mathbb T}$ and the sentences $\Gamma$ and $\Psi_{\mathbb T}$ be those of [the grid sentence](grid-sentence.md) and [the tiling sentence of a set of tiles](tiling-sentence.md). Then, for every finite set $\mathbb T$ of tiles:

1. $\Gamma \wedge \Psi_{\mathbb T}$ is a sentence of the [general one-dimensional fragment](general-one-dimensional-fragment.md) $\mathrm{GF}_1$ over $\sigma_{\mathbb T}$;
2. $\Gamma \wedge \Psi_{\mathbb T}$ is true in some $\sigma_{\mathbb T}$-structure with a nonempty domain if and only if there is a $\mathbb T$-tiling of $\mathbb N \times \mathbb N$.

Moreover, there is a computable function $g : \mathbb N \to \mathbb N$ that sends the code of each finite set $\mathbb T$ of tiles to the code of $\Gamma \wedge \Psi_{\mathbb T}$ and such that, for every $n \in \mathbb N$, $n$ is in the $\mathbb N \times \mathbb N$ tiling problem if and only if $g(n)$ is in the [satisfiability problem](satisfiability-problem-of-gf1.md) $\mathrm{Sat}(\mathrm{GF}_1)$. So the $\mathbb N \times \mathbb N$ tiling problem many-one reduces to $\mathrm{Sat}(\mathrm{GF}_1)$.

The page assumes the colours and the coding of finite sets of tiles of the page on the $\mathbb N \times \mathbb N$ tiling problem, and that, in the vocabulary $\mathcal T$ and with the variables and the coding of sentences of the page on the satisfiability problem, $H := R^2_0$, $V := R^2_1$ and $P_t := R^1_{c(t)}$ for a fixed computable bijection $c$ from the tiles onto $\mathbb N$, and the variables $x$, $y$, $z$, $w$ are $x_1$, $x_2$, $x_3$, $x_4$.

## Remarks

In the proof of Proposition C.1 (Appendix C, p. 291) the source fixes no coding of sentences and no choice of symbols or variables; the page adds the codings, the choice of symbols and variables, and that structures have nonempty domains. The page reads a block $\forall y_1 \cdots \forall y_k\, \varphi$ of universal quantifiers as $\neg \exists y_1 \cdots \exists y_k\, \neg \varphi$, $\varphi \to \psi$ as $\neg(\varphi \wedge \neg \psi)$ and $\varphi \vee \psi$ as $\neg(\neg \varphi \wedge \neg \psi)$, with the terms of each finite conjunction and disjunction in a fixed order; so rewritten, $\Gamma$ and $\Psi_{\mathbb T}$ are sentences of $\mathrm{GF}_1$.

## Depends on

- [The ℕ × ℕ tiling problem](grid-tiling-problem.md)
- [The grid sentence](grid-sentence.md)
- [The tiling sentence of a set of tiles](tiling-sentence.md)
- [General one-dimensional fragment of first-order logic](general-one-dimensional-fragment.md)
- [The satisfiability problem of the general one-dimensional fragment](satisfiability-problem-of-gf1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The grid ℕ × ℕ maps homomorphically into every nonempty model of the grid sentence](grid-maps-into-models-of-the-grid-sentence.md)

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: the proof of Proposition C.1, Appendix C, p. 291 (the reduction).
