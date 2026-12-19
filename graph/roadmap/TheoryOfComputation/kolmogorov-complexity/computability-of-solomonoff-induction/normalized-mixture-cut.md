# The lower bounds for the normalized measure mixture

For a universal monotone machine $U$ with output in a finite alphabet
$\mathcal X$ of at least two symbols, let $\overline M_U(x)$ be the probability
that fair random input produces an infinite output beginning with $x$.
Writing $\epsilon$ for the empty word, the normalized mixture is the
probability measure with cylinder masses

$$
\overline M_{\mathrm{norm},U}(x)=\frac{\overline M_U(x)}{\overline M_U(\epsilon)}.
$$

The question is to substantiate the two exclusions in Leike and Hutter's
Corollary 5: a single choice of $U$ for which the set

$$
\{(x,q)\in\mathcal X^*\times\mathbb Q:\overline M_{\mathrm{norm},U}(x)>q\}
$$

is neither $\Sigma^0_2$ nor $\Pi^0_2$. The proof calls for the comparison
of the two cylinder masses after multiplication by the same positive
constant, and for the step from a one-sided cut classification of a
probability measure to an approximation of its masses. Distinguish those two
steps and specify their sources for the strict rational cut above.

## Depends on

- [Solomonoff's prior and the measure mixture](solomonoff-s-prior-and-the-measure-mixture.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [A second-level arithmetical set that is not limit computable](pi02-separating-set.md)
- [Encoding membership by the masses of two binary cylinders](paired-cylinder-mass-gap.md)
- [The witness machine on a larger output alphabet](finite-alphabet-witness.md) (for nonbinary output).

## Sources

- J. Leike and M. Hutter, [*On the Computability of Solomonoff Induction and Knowledge-Seeking*](https://doi.org/10.1007/978-3-319-24486-0_24), ALT 2015, pp. 364–378. [arXiv:1507.04124v1](https://arxiv.org/abs/1507.04124v1), §3 after Eq. (4) (normalization by the mass of the empty word) and Corollary 5 with its proof.
