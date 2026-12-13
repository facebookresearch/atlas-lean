# The grid ℕ × ℕ maps homomorphically into every nonempty model of the grid sentence

Let $H$ and $V$ be binary relation symbols, and let $\mathfrak G := (\mathbb N \times \mathbb N, H^{\mathfrak G}, V^{\mathfrak G})$ be the $\{H, V\}$-structure with

$$
H^{\mathfrak G} := \{ ((i, j), (i + 1, j)) : i, j \in \mathbb N \}, \qquad V^{\mathfrak G} := \{ ((i, j), (i, j + 1)) : i, j \in \mathbb N \}.
$$

If $\mathfrak M$ is an $\{H, V\}$-structure with a nonempty domain $M$ that satisfies the [grid sentence](grid-sentence.md) $\Gamma$, then there is a homomorphism $h : \mathfrak G \to \mathfrak M$: a map $h : \mathbb N \times \mathbb N \to M$ such that, for all $i, j \in \mathbb N$,

$$
(h(i, j), h(i + 1, j)) \in H^{\mathfrak M} \qquad \text{and} \qquad (h(i, j), h(i, j + 1)) \in V^{\mathfrak M}.
$$

The page assumes that the domain of $\mathfrak M$ is nonempty.

## Remarks

The source states: "The infinite grid $\mathbb N \times \mathbb N$ can be represented by a $\tau$-structure $\mathfrak G := (\mathbb N \times \mathbb N, H^{\mathfrak G}, V^{\mathfrak G})$, where $H^{\mathfrak G} := \{((i, j), (i + 1, j)) \mid i, j \in \mathbb N\}$ and $V^{\mathfrak G} := \{((i, j), (i, j + 1)) \mid i, j \in \mathbb N\}$." (proof of Proposition C.1, Appendix C, p. 290) and "It is straightforward to show that if $\mathfrak M$ is a $\tau$-model such that $\mathfrak M \models \Gamma$, then there exists a homomorphism $h : \mathfrak G \to \mathfrak M$." (p. 291), where $\tau = \{H, V\}$. It does not say that models have nonempty domains; the page adds that assumption.

## Depends on

- [The grid sentence](grid-sentence.md)

## Proof depends on

None.

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: the proof of Proposition C.1, Appendix C, pp. 290–291 (the structure $\mathfrak G$ and the homomorphism into every model of $\Gamma$).
