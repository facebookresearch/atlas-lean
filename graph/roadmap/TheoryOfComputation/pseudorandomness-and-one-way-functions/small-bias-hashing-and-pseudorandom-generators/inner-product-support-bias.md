# The two parity classes of the inner product have exact small-bias parameters

Encode one $m$-bit argument by a subset $A$, and the other by a word $x$ of signs; their
inner-product sign is $\chi_A(x)$. Condition on this sign being $s\in\{-1,1\}$. For
$m>0$, the normalized conditional bias at frequency $(B,z)$ other than the constant is
$s\chi_B(z)/(2^m+s)$. Thus every nontrivial parity attains the same absolute bias, and
the mod-two inner-product-one support (sign $-1$) has optimal parameter $1/(2^m-1)$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 6.7, p. 164, which asks for the least parity-bias bound for uniform inputs on the support of the mod-two inner product. The signed coefficients for both parity classes and their attaining frequencies are computed here for positive half-dimension.
