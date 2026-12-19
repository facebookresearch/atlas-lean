# Cut elimination for the multiplicative-additive Lambek calculus with subexponentials

**Theorem (Kanovich, Kuznetsov, Nigam and Scedrov).** Let $\Sigma$ be a subexponential signature, and let $\mathrm{SMALC}_\Sigma + (\mathrm{cut})$ be the calculus obtained from the cut-free calculus $\mathrm{SMALC}_\Sigma$ of the [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md) by adding the cut rule

$$
\frac{\Pi \to A \qquad \Gamma_1, A, \Gamma_2 \to C}{\Gamma_1, \Pi, \Gamma_2 \to C}\ (\mathrm{cut}),
$$

where $A$ and $C$ are formulas and $\Pi$, $\Gamma_1$ and $\Gamma_2$ are finite, possibly empty, sequences of formulas. Then a sequent is derivable in $\mathrm{SMALC}_\Sigma + (\mathrm{cut})$ if and only if it is derivable in $\mathrm{SMALC}_\Sigma$.

## Remarks

Corollary 3 of the source (p. 15): adding the cut rule to $\mathrm{SMALC}_\Sigma$ derives no new sequents, a sequent being derivable in $\mathrm{SMALC}_\Sigma + (\mathrm{cut})$ exactly when it is derivable in $\mathrm{SMALC}_\Sigma$. Because the cut rule has a special status, the source always says explicitly whether a derivation uses it: $\mathrm{SMALC}_\Sigma$ names the cut-free calculus and $\mathrm{SMALC}_\Sigma + (\mathrm{cut})$ the calculus with cut (p. 5).

## Depends on

- [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov, "Subexponentials in non-commutative linear logic", *Mathematical Structures in Computer Science* 29(8), 2019, pp. 1217–1249, [doi:10.1017/S0960129518000117](https://doi.org/10.1017/S0960129518000117); read as the authors' preprint [arXiv:1709.03607v1](https://arxiv.org/abs/1709.03607v1), 30 pp., the only version on arXiv, since the published version could not be opened; locators and quotes refer to that preprint: Section 2, pp. 4–5 (the cut rule and the notation), and Section 5, Corollary 3, p. 15.
