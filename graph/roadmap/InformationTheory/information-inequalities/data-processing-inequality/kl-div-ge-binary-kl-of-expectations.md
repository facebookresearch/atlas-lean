# Relative entropy bounds the binary relative entropy of expectations

Let $P_1$ and $P_2$ be probability measures on a measurable space $(\Omega, \mathcal F)$, and let $Z : \Omega \to [0, 1]$ be
measurable, with expectations $\mathbb E_1[Z]$ and $\mathbb E_2[Z]$ under $P_1$ and $P_2$. Then

$$
D(P_1 \,\|\, P_2) \ge \mathrm{kl}\bigl(\mathbb E_1[Z] \,\big\|\, \mathbb E_2[Z]\bigr),
$$

an inequality in $[0, \infty]$, where $D$ is the [relative entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) and $\mathrm{kl}$ the
[binary relative entropy](../binary-relative-entropy/binary-relative-entropy.md).

## Depends on

- [Relative entropy of measures](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Binary relative entropy](../binary-relative-entropy/binary-relative-entropy.md)

## Proof depends on

- [Data-processing inequality for the Kullback–Leibler divergence](kl-div-map-le.md)
- [Chain rule for the relative entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)
- [Weak converse for randomized binary testing](../../not-yet-classified/part-02/weak-converse-binary-test.md), which also gives the inequality: apply it to the kernel that maps $\omega$ to the Bernoulli law with parameter $Z(\omega)$, whose acceptance probabilities are $\mathbb E_1[Z]$ and $\mathbb E_2[Z]$

## Proof outline

On $\Omega \times [0, 1]$, with the Lebesgue measure $\lambda$ on the second factor, take
$E = \{(\omega, x) : x \le Z(\omega)\}$. The product with $\lambda$ does not change the relative entropy,
$D(P_1 \otimes \lambda \,\|\, P_2 \otimes \lambda) = D(P_1 \,\|\, P_2)$; the data-processing inequality for the indicator of
$E$ bounds this below by the binary relative entropy of $(P_1 \otimes \lambda)(E)$ and $(P_2 \otimes \lambda)(E)$; and by
Fubini's theorem $(P_j \otimes \lambda)(E) = \mathbb E_j[Z]$.

## Sources

- A. Garivier, P. Ménard and G. Stoltz, "Explore first, exploit next: the true shape of regret in bandit problems", *Mathematics of Operations Research* 44(2) (2019), 377–399, <https://doi.org/10.1287/moor.2017.0928>; read in the authors' version arXiv:1602.07182v3 (13 October 2018), which carries the journal's DOI; numbering of v3: Lemma 1 and its proof (Section 2.1, p. 8 there) and Lemma 5 (Appendix A, the data-processing inequality).
- O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, "Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited", *Proceedings of the 32nd International Conference on Algorithmic Learning Theory* (ALT 2021), PMLR 132, [PDF](https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf), Lemma 6 (p. 8 of the PMLR PDF), quoting Lemma 1 of Garivier, Ménard and Stoltz.
