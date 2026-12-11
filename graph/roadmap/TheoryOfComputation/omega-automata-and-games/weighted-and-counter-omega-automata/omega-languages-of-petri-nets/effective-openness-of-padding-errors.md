# Padding errors form an effectively open set disjoint from the code

For a finite alphabet $\Sigma$ with at least two letters, let $h:\Sigma^\omega\to\Gamma^\omega$ be the alternating padding code and $\mathcal L$ its fixed padding-error language, where $\Gamma$ extends $\Sigma$ by the three fresh code symbols. The language $\mathcal L$ is an arithmetical $\Sigma^0_1$ subset of $\Gamma^\omega$ disjoint from $h(\Sigma^\omega)$. Thus the errors are effectively open: they form a computably enumerable union of prefix cylinders.

## Proof idea

The source writes $\mathcal L$ as the union of cylinders specified by finite error witnesses. It distinguishes $\mathcal L$ from the whole complement of the code image.

## Depends on

- [Alternating padding code for infinite words](alternating-padding-code.md)
- [The padding-error language](padding-error-language.md)
- [Borel classes of infinite words](borel-classes-of-infinite-words.md)

## Proof depends on

None.

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), §4, the disjoint decomposition after Lemma 4.5; proof of Theorem 5.4 (arithmetical complexity of the error language).
