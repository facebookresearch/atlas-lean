# Odd-primary generation by the complex J Thom extension

**Theorem.** Fix an odd prime $p$ and an integer $k\ge 1$. Let $BP$ be the $p$-local Brown–Peterson spectrum, with coefficient ring $BP_*=\pi_*(BP)$ and ring of cooperations $BP_*BP=\pi_*(BP\wedge BP)$. For a spectrum $X$, write $BP_*(X)=\pi_*(BP\wedge X)$. Let $x$ generate $\pi_{4k-1}(U)\cong\mathbb Z$ for the stable unitary group $U$, and let $\xi$ be the stable complex bundle over the sphere $S^{4k}$ classified by clutching with $x$. Write $T(\xi)$ for its Thom spectrum with bottom cell in degree zero and $S^0$ for the sphere spectrum. The cofiber sequence

$$
S^0\longrightarrow T(\xi)\longrightarrow \Sigma^{4k}S^0
$$

induces the following extension of graded $BP_*BP$-comodules:

$$
0\longrightarrow BP_*\longrightarrow BP_*(T(\xi))\longrightarrow \Sigma^{4k}BP_*\longrightarrow 0.
$$

Here $\Sigma^{4k}$ suspends the sphere spectrum by $4k$ and shifts the grading of the coefficient comodule up by $4k$. The class of this extension generates the filtration-one Adams–Novikov group $\operatorname{Ext}^{1,4k}_{BP_*BP}(BP_*,BP_*)$ in internal degree $4k$. If the group is zero, the extension class is zero.

The map $\Sigma^{4k-1}S^0\to S^0$ attaching the top $4k$-cell to the bottom sphere is the complex $J$-image of $x$, and the Thom cofiber comparison identifies its filtration-one class with the comodule extension. The denominator argument for that comparison shows that the $p$-part of the reduced denominator of the multiplicative genus evaluation on $x$ divides the order of the extension class. The Bott-generator evaluation gives the value $\pm B_{2k}/(2k)$, with $B_{2k}$ the $2k$-th Bernoulli number. The odd-primary filtration-one calculation gives the same $p$-part as the order of the entire group, so the extension class generates it.

## Depends on

- [Complex Bott periodicity](../bott-periodicity.md)

## Proof depends on

- [The Whitehead J-homomorphism](j-homomorphism.md)
- [Bernoulli evaluation on a complex Bott generator](bernoulli-evaluation-of-bott-generator.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 5, §3, Theorem 5.3.5(a)–(b), p. 166; equations (5.3.9)–(5.3.10) and the denominator argument, p. 169; and Theorem 5.3.11, the order comparison following it, and Corollary 5.3.12, p. 170.
