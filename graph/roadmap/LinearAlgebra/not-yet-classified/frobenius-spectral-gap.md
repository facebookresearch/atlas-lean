# The unique Frobenius-best Kronecker product can be poor in spectral norm

Take $d\ge3$ and let $E=\operatorname{diag}(1,0,\ldots,0)$ and $P=I-E$ on $\mathbb R^{d+1}$.
Thus $E$ has rank one and $P$ has rank $d$. Put $L=(2/d)P\otimes P$ and $T=E\otimes E+L$.
Among all real Kronecker products $A\otimes B$ with both factors of size $(d+1)\times(d+1)$,
the minimum Frobenius error is one, attained exactly when $A\otimes B=L$. This does not
assert uniqueness of the factors. For every real $t$, the spectral error of $tL$ equals
$\max(1,(2/d)|1-t|)$; the single product $E\otimes E$ instead gives spectral error $2/d<1$.

## Sources

- M. Dressler, A. Uschmajew and V. Chandrasekaran, *Kronecker Product Approximation of Operators in Spectral Norm via Alternating SDP*, SIAM Journal on Matrix Analysis and Applications 44 (2023), no. 4, 1693–1708, [DOI](https://doi.org/10.1137/22M1509953), read in [arXiv:2207.03186v2](https://arxiv.org/pdf/2207.03186v2#page=4), Algorithm 1 and Example 2.1, (2.1)–(2.2), pp. 4–5. The authors credit the rearranged-SVD algorithm to Van Loan and Pitsianis [VLP93], not consulted here. The example is specialized to equal local dimensions and leading coefficient two. Product uniqueness and the exact rescaling formula are proved here.
