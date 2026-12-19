# Adding the same conditional kernel preserves divergence

Let $\mu,\nu$ be finite measures on a measurable space $X$, and let $\kappa$ be a Markov kernel from $X$ to a second measurable space. Write $D$ for Mathlib’s Kullback–Leibler divergence, valued in $[0,\infty]$: its finite-measure formula adds the mass correction $\nu(X)-\mu(X)$ to the log-likelihood integral. Then $D(\mu\otimes\kappa\,\Vert\,\nu\otimes\kappa)=D(\mu\,\Vert\,\nu)$, where each composition-product is the joint measure of input and output.

Source: Mathlib, [`InformationTheory.klDiv_compProd_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/KullbackLeibler/ChainRule.lean#L180 "InformationTheory.klDiv_compProd_left").
