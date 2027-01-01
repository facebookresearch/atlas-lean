# Naturality of the tensor comparison for adic completion

Let $I$ be an ideal of a commutative ring $R$ with identity. Write hats for $I$-adic completion. For each $R$-module $X$, let

$$
\theta_X:\widehat R\otimes_R X\longrightarrow\widehat X,\qquad
b\otimes x\longmapsto b\widehat x
$$

be the canonical $\widehat R$-linear map, where $\widehat x$ is the image of $x$ in $\widehat X$. For every $R$-linear map $f:M\to N$ between $R$-modules, the induced map $\widehat f$ makes the square commute:

$$
\begin{array}{ccc}
\widehat R\otimes_R M & \xrightarrow{\mathrm{id}_{\widehat R}\otimes f} & \widehat R\otimes_R N \\
\theta_M\downarrow & & \downarrow\theta_N \\
\widehat M & \xrightarrow{\widehat f} & \widehat N .
\end{array}
$$

## Sources

- Mathlib: [AdicCompletion.ofTensorProduct_naturality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/AsTensorProduct.lean#L71 "AdicCompletion.ofTensorProduct_naturality"), with [AdicCompletion.ofTensorProduct_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/AsTensorProduct.lean#L65 "AdicCompletion.ofTensorProduct_tmul") for the comparison on pure tensors.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), Worldwide Center of Mathematics, 1 September 2013, proof of Corollary (22.22)(1), p. 135, for the square with an inclusion $JM\hookrightarrow M$ for a second ideal $J$ of $R$.
