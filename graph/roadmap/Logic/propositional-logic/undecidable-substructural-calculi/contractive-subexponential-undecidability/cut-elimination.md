# Cut elimination for the multiplicative-additive Lambek calculus with subexponentials

**Theorem (Kanovich, Kuznetsov, Nigam and Scedrov).** Let $\Sigma$ be a subexponential signature, and let $\mathrm{SMALC}_\Sigma + (\mathrm{cut})$ be the calculus obtained from the cut-free calculus $\mathrm{SMALC}_\Sigma$ of the [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md) by adding the cut rule

$$
\frac{\Pi \to A \qquad \Gamma_1, A, \Gamma_2 \to C}{\Gamma_1, \Pi, \Gamma_2 \to C}\ (\mathrm{cut}),
$$

where $A$ and $C$ are formulas and $\Pi$, $\Gamma_1$ and $\Gamma_2$ are finite, possibly empty, sequences of formulas. Then a sequent is derivable in $\mathrm{SMALC}_\Sigma + (\mathrm{cut})$ if and only if it is derivable in $\mathrm{SMALC}_\Sigma$.

## Remarks

The source states: "Corollary 3. A sequent is derivable in $\mathrm{SMALC}_\Sigma + (\mathrm{cut})$ if and only if it is derivable in $\mathrm{SMALC}_\Sigma$." (p. 15), and: "Due to the special status of the cut rule, we always explicitly state whether we're using it in our derivations. Namely, we use the notation $\mathrm{SMALC}_\Sigma$ for the cut-free calculus and $\mathrm{SMALC}_\Sigma + (\mathrm{cut})$ for the calculus with the cut rule." (p. 5).

## Depends on

- [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov, "Subexponentials in non-commutative linear logic", *Mathematical Structures in Computer Science* 29(8), 2019, pp. 1217–1249, [doi:10.1017/S0960129518000117](https://doi.org/10.1017/S0960129518000117); read as the authors' preprint [arXiv:1709.03607v1](https://arxiv.org/abs/1709.03607v1), 30 pp., the only version on arXiv, since the published version could not be opened; locators and quotes refer to that preprint: Section 2, pp. 4–5 (the cut rule and the notation), and Section 5, Corollary 3, p. 15.
