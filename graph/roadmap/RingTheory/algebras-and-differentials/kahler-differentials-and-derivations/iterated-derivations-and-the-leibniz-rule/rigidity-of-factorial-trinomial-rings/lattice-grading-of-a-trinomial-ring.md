# Lattice grading of a trinomial ring

**Definition (Arzhantsev, §2, p. 3).** Let $K$ be an algebraically closed field of characteristic zero. For $i=0,1,2$, let $T_{i1},\ldots,T_{in_i}$ be disjoint nonempty blocks of variables, and let $M_i=\prod_{j=1}^{n_i}T_{ij}^{\ell_{ij}}$ with all exponents positive. Write $A=K[T_{ij}]/(M_0+M_1+M_2)$ and $n=n_0+n_1+n_2$.

For the standard basis vectors $e_{ij}$ of $\mathbb Z^n$, define $L:\mathbb Z^n\to\mathbb Z^2$ by $L(e_{ij})=\ell_{ij}v_i$, where $v_0=(-1,-1)$, $v_1=(1,0)$, and $v_2=(0,1)$. Put $N=\ker L$ and $M=\operatorname{Hom}_{\mathbb Z}(N,\mathbb Z)$. The degree of $T_{ij}$ is the element of $M$ given by restricting the $(i,j)$ coordinate functional to $N$. The three monomials then have the same degree, so the polynomial grading induces an $M$-grading on $A$.

## Depends on

- [Graded Algebra](../../../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md) gives the graded quotient construction for the homogeneous relation $M_0+M_1+M_2$.

## Sources

- Ivan Arzhantsev, *On rigidity of factorial trinomial hypersurfaces*, *International Journal of Algebra and Computation* **26** (2016), no. 5, 1061–1070, DOI `10.1142/S0218196716500442`; [arXiv:1601.02251v3](https://arxiv.org/abs/1601.02251v3), §2, p. 3, construction of the grading immediately after Lemma 1.
