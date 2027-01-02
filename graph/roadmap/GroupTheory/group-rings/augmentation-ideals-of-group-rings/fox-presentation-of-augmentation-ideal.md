# Fox presentation of the augmentation ideal

Let $R$ be a commutative ring and $G$ a group with presentation $\langle X \mid T \rangle$,
where $X$ is a finite set with decidable equality and $T$ is any set of words in the free group
$F(X)$. Write $\pi : F(X) \to G$ for the presentation map. Consider the left $R[G]$-linear maps

$$
R[G]^{(T)} \xrightarrow{d_2} R[G]^X \xrightarrow{d_1} R[G]
$$

with $d_2(e_r)=(D_x^\pi(r))_{x \in X}$ the vector of evaluated Fox derivatives of each relator
$r$, and $d_1(e_x)=\pi(x)-1$ for each generator $x$. Here $e_r,e_x$ denote the corresponding
basis vectors, and the module on $T$ uses finite support. Either indexing set may be empty.

Then $\ker d_1=\operatorname{im} d_2$ and $\operatorname{im} d_1$ is the augmentation ideal of
$R[G]$, the kernel of the coefficient sum.

## Sources

- R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*, Ann. of Math. 57 (1953), 547–560, formalized here.
