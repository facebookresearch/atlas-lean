# Spectral norm of planted-clique noise

There is an absolute constant $C>0$ such that for
all $n\ge1$, every fixed planted set $S$, and every $t>0$, the signed noise matrix $W$ of
$G(n,1/2,S)$ satisfies $\Pr[\lVert W\rVert_{2\to2}>C(\sqrt n+t)]\le 4e^{-t^2}$. Its diagonal
and its $S\times S$ block are zero; every other entry is $+1$ for an edge and $-1$ for a nonedge.
In particular, $\Pr[\lVert W\rVert_{2\to2}>2C\sqrt n]\le 4e^{-n}$.

## Sources

- A. S. Bandeira and R. van Handel, *Sharp nonasymptotic bounds on the norm of random matrices with independent entries*, [Corollary 3.12, p. 20 of the authors' reprint](https://arxiv.org/pdf/1408.6185#page=20). For a symmetric matrix with independent, symmetrically distributed upper-triangular entries, the corollary gives a Gaussian norm tail with prefactor $n$, in terms of the largest row sum of entry variances and a uniform entry bound. The masked planted-clique specialization, the stated normalization of its tail, and the choice $C=18$ are not stated there and are proved here.
