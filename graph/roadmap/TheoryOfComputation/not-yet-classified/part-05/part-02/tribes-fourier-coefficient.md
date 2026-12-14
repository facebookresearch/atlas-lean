# Fourier coefficients of tribes

Divide $sw$ input bits into $s$ blocks of width $w$.
Encode true as $-1$. The tribes DNF is true when at least one block is entirely true. Write
$T_j$ for the coordinates of the Fourier character in block $j$, and let $e_j$ be one for
$T_j=\varnothing$ and zero otherwise. Its Fourier coefficient is
$2\prod_j(e_j-(-1)^{|T_j|}/2^w)-\prod_j e_j$, including the constant coefficient.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Fact 4.10 and Proposition 4.14, pp. 96–97, give the tribes acceptance probability and Fourier coefficients, separating the empty frequency from frequencies meeting a positive number of blocks. The single block-product formulation with its endpoint conventions is proved here.
