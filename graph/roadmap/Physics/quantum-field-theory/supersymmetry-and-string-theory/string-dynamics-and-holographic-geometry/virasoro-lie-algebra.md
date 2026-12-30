# Virasoro Lie algebra

**Definition.** All vector spaces are over $\mathbb{C}$.

- The **Virasoro algebra** $\mathrm{Vir}$ is the vector space with basis $\{L_m:m\in\mathbb{Z}\}\cup\{c\}$ and the bilinear, antisymmetric bracket determined by

    $$
    [L_m,L_n]=(m-n)\,L_{m+n}+\frac{c}{12}\,m(m^2-1)\,\delta_{m+n,0},\qquad [c,L_m]=0\qquad(m,n\in\mathbb{Z}),
    $$

    where $\delta_{m+n,0}$ is $1$ if $m+n=0$ and $0$ otherwise.

## Remarks

The source's claims beyond the statement above. The source says that the vector fields $l_n = z^{n+1}\partial_z$, whose commutators are $[l_n,l_m]=(m-n)\,l_{m+n}$, give the first part of the Virasoro algebra (Section 4.5.2, equation (4.44) and the display after it, p. 96). The source explains that the extra term $\frac{c}{12}m(m^2-1)\delta_{m+n,0}$ in the bracket is the reason $c$ is called the central charge, a central charge being an extra term in an algebra that commutes with everything else (Section 4.5.2, p. 95).

## Sources

- D. Tong, *Lectures on String Theory*, University of Cambridge Part III lecture notes ([arXiv:0908.0333v3](https://arxiv.org/abs/0908.0333v3)), §4.5.2, equation (4.44).
- V. G. Kac, A. K. Raina and N. Rozhkovskaya, *Bombay Lectures on Highest Weight Representations of Infinite Dimensional Lie Algebras*, 2nd edition, Advanced Series in Mathematical Physics 29, World Scientific, 2013, Lecture 1 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.9 (not read; unverified).
