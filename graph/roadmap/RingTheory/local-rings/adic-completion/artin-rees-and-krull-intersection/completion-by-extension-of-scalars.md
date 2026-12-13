# Adic completion of a finite module by extension of scalars

Fix an ideal $I$ of a commutative Noetherian ring $A$ with identity and a finitely generated
$A$-module $M$. Write $\widehat A=\varprojlim_n A/I^n$ and $\widehat M=\varprojlim_n M/I^nM$.
The canonical $\widehat A$-linear map

$$
\widehat A\otimes_A M\longrightarrow\widehat M,\qquad b\otimes m\longmapsto b\widehat m,
$$

is an isomorphism. Here $\widehat m$ denotes the compatible family of residue classes of $m$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 3, 2012 version](https://web.mit.edu/18.705/www/12Nts.pdf), Corollary 22.17, p. 119, with the description of completion in Proposition 22.7.
- The Stacks Project, version 58aa526, [Lemma 10.97.1(3) (Tag 00MA)](https://stacks.math.columbia.edu/tag/00MA).
- Formal statement: [AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/AsTensorProduct.lean#L315 "AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian").
