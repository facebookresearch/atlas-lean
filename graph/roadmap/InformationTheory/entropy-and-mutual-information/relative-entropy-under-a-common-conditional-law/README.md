# Relative entropy under a common conditional law

Let $\mu,\nu$ be finite measures on a measurable space $X$, and let $\kappa$ be a Markov kernel from $X$ to a second measurable space. Write $D$ for Mathlib’s Kullback–Leibler divergence, valued in $[0,\infty]$: its finite-measure formula adds the mass correction $\nu(X)-\mu(X)$ to the log-likelihood integral. Then $D(\mu\otimes\kappa\,\Vert\,\nu\otimes\kappa)=D(\mu\,\Vert\,\nu)$, where each composition-product is the joint measure of input and output.

## Idea

The chain rule separates the divergence of the input laws from the discrepancy between the two conditional laws at a common input. When both kernels are $\kappa$, the second term compares $\mu\otimes\kappa$ with itself, so it vanishes.

## Statements

- [Adding the same conditional kernel preserves divergence](adding-the-same-conditional-kernel-preserves-div.md) (`InformationTheory.klDiv_compProd_left`)
