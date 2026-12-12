# Divergence between the expectations of a function with values in the unit interval

Let $P_1$ and $P_2$ be probability measures on a measurable space $(\Omega, \mathcal F)$, and let $Z : \Omega \to [0, 1]$ be
measurable, with expectations $\mathbb E_1[Z]$ and $\mathbb E_2[Z]$ under $P_1$ and $P_2$. Then

$$
\mathrm{KL}(P_1, P_2) \ge \mathrm{kl}\bigl(\mathbb E_1[Z], \mathbb E_2[Z]\bigr),
$$

an inequality in $[0, \infty]$. Here $\mathrm{KL}$ is the [relative entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
and $\mathrm{kl}(p, q) = p \log \frac pq + (1 - p) \log \frac{1 - p}{1 - q}$, for $p, q \in [0, 1]$, is the relative entropy
of the Bernoulli distribution with mean $p$ with respect to the one with mean $q$ (natural logarithm, $0 \log 0 = 0$, and
$\mathrm{kl}(p, q) = \infty$ when $p > 0 = q$ or $p < 1 = q$).

For an event $E$, taking $Z = \mathbf 1_E$ gives $\mathrm{KL}(P_1, P_2) \ge \mathrm{kl}(P_1(E), P_2(E))$, the
[data-processing inequality](kl-div-map-le.md) for the indicator of $E$. The general case follows by applying that
case on $\Omega \times [0, 1]$, with the Lebesgue measure $\lambda$ on the second factor, to
$E = \{(\omega, x) : x \le Z(\omega)\}$: then $(P_j \otimes \lambda)(E) = \mathbb E_j[Z]$ and
$\mathrm{KL}(P_1 \otimes \lambda, P_2 \otimes \lambda) = \mathrm{KL}(P_1, P_2)$.

## Depends on

- [Relative entropy of measures](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Data-processing inequality for the Kullback–Leibler divergence](kl-div-map-le.md)
- [Chain rule for the relative entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)

## Sources

- A. Garivier, P. Ménard and G. Stoltz, "Explore first, exploit next: the true shape of regret in bandit problems", *Mathematics of Operations Research* 44(2) (2019), 377–399, <https://doi.org/10.1287/moor.2017.0928>; read in the authors' version arXiv:1602.07182v3 (13 October 2018), which carries the journal's DOI; numbering of v3: Lemma 1 and its proof (Section 2.1, p. 8 there) and Lemma 5 (Appendix A, the data-processing inequality).
- O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, "Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited", *Proceedings of the 32nd International Conference on Algorithmic Learning Theory* (ALT 2021), PMLR 132, [PDF](https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf), Lemma 6 (p. 8 of the PMLR PDF), quoting Lemma 1 of Garivier, Ménard and Stoltz.
