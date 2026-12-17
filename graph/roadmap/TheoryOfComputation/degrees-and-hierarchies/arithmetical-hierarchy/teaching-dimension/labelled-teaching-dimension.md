# Teaching sets and teaching dimension

Let $\mathcal L$ be a family of subsets of $\mathbb N$ and $L\in\mathcal L$. A finite sample $T\subseteq\mathbb N\times\{+,-\}$ is consistent with $L$ if each positive example belongs to $L$ and each negative example lies outside $L$. It teaches $L$ in $\mathcal L$ if $L$ is the only member consistent with $T$; uniqueness is of sets, not of indices.

The teaching dimension $\mathrm{TD}(L,\mathcal L)$ is the minimum size of such a sample, or $\infty$ if none is finite. The family dimension is $\mathrm{TD}(\mathcal L)=\sup_{L\in\mathcal L}\mathrm{TD}(L,\mathcal L)$. A teaching sample may be empty.

## Example

In the family consisting of the empty set and $\{i\}$ for each positive integer $i$, one positive example teaches each singleton, but no finite sample teaches the empty set. Thus the family dimension is infinite.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. A. Beros, Z. Gao and S. Zilles, [“Classifying the Arithmetical Complexity of Teaching Models”](https://doi.org/10.1007/978-3-319-46379-7_10), *Algorithmic Learning Theory* (ALT 2016), LNCS 9925, pp. 145–160. Locators refer to [arXiv:1610.08590v1](https://arxiv.org/abs/1610.08590v1): §3, paragraphs preceding Definition 3 and Definition 3; §6, opening example.
