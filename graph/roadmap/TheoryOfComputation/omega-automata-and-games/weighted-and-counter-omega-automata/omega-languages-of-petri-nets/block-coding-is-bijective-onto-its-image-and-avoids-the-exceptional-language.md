# Block coding is bijective onto its image and avoids the exceptional language

Let $\Sigma$ be a finite alphabet with at least two letters. Choose three pairwise distinct letters $A,B,0$ outside $\Sigma$ and put $\Gamma=\Sigma\cup\{A,B,0\}$. In the coding $h:\Sigma^\omega\to\Gamma^\omega$, block $n\ge1$ of $h(x)$ is $M_n\,0^n\,x(n)$, where $M_n=A$ for odd $n$ and $M_n=B$ for even $n$.

The map $h:\Sigma^\omega\to h(\Sigma^\omega)$ is a bijection. With positions numbered from one, its inverse reads the letter of $w\in h(\Sigma^\omega)$ at position

$$
P_n=\frac{n(n+1)}{2}+2n
$$

to recover the $n$th input letter. In particular $P_1=3$. No image word belongs to the exceptional language $\mathcal L=\mathcal L_1\cup\mathcal L_2$:

$$
h(\Sigma^\omega)\cap\mathcal L=\varnothing.
$$

## Depends on

- [The coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md)
- [The exceptional language of the block coding](words-outside-the-coding.md): $\mathcal L_1$ consists of words without a prefix $A\,0\,a\,B$ for $a\in\Sigma$. In a factor tested by $\mathcal L_2$, the second zero run must be no longer than the first.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): the codomain here is the image, not all of $\Gamma^\omega$.

## Proof depends on

- [A function on a nonempty set has a left inverse if and only if it is injective](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/one-sided-inverses.md): reading the last letter of each block gives a left inverse on the image.

## Sources

The decoding formula and exclusion of both exceptional cases are derived here.

- Olivier Finkel and Michał Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088, [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), §4, p. 252 for the coding and p. 258 for the disjoint decomposition of the enlarged word space, §5, p. 263 for the fixed alphabet with at least two letters (not read; unverified).
