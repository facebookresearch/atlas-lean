# Larger matrices need fewer of them for freeness to stay undecidable

Deciding freeness for $k+1$ matrices of size $d \times d$ would decide it for $kd+1$ elements of the underlying semiring.

**Theorem.** Let $D$ be a semiring with a recursive underlying set and let $k$ and $d$ be positive integers. If $\mathrm{Free}(k+1)[D^{d \times d}]$ is decidable, then $\mathrm{Free}(kd+1)[D]$ is decidable.

Applied to $D = \mathbb{N}^{3 \times 3}$ and the undecidability for $13$ matrices, it gives undecidability with fewer matrices of larger size: for every $h\in\mathbb N$, $\mathrm{Free}(7+h)[\mathbb N^{6\times6}]$, $\mathrm{Free}(5+h)[\mathbb N^{9\times9}]$, $\mathrm{Free}(4+h)[\mathbb N^{12\times12}]$, $\mathrm{Free}(3+h)[\mathbb N^{18\times18}]$ and $\mathrm{Free}(2+h)[\mathbb N^{36\times36}]$ are undecidable (Corollary 8.3 in the numbering of arXiv:0808.3112v4, Corollary 8.6 in the published version).

## Depends on

- [The freeness problem for semigroups](the-freeness-problem-for-semigroups.md)

## Proof depends on

None.

## Sources

- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used and whose published numbering was not checked except where stated: Theorem 8.1 with its proof, and Corollary 8.3, which the published version, read in its open-access copy at <https://www.numdam.org/item/10.1051/ita/2012010.pdf>, numbers Corollary 8.6.
