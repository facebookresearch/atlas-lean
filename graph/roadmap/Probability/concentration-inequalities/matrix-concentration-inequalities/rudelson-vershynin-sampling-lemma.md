# Rudelson–Vershynin sampling lemma

There is an absolute constant $C>0$ with the following property. Let $d\ge 1$ and $M\ge 0$, and let $y$ be a random vector in $\mathbb R^d$ with $\|y\|_2\le M$ almost surely and $\|\mathbb E\,yy^{\mathsf T}\|_2\le 1$. Here $\|\cdot\|_2$ is the Euclidean norm on vectors and the spectral norm, the largest singular value, on matrices, and $\mathbb E\,yy^{\mathsf T}$ is the [expectation of the random matrix](expect.md) $yy^{\mathsf T}$. Let $q\ge 2$ be an integer, let $y_1,\dots,y_q$ be independent random vectors, each distributed as $y$, and put

$$a=CM\sqrt{\frac{\log q}{q}}.$$

If $a<1$, then

$$\mathbb E\,\Bigl\|\frac1q\sum_{i=1}^q y_iy_i^{\mathsf T}-\mathbb E\,yy^{\mathsf T}\Bigr\|_2\le a.$$

It is a law of large numbers for symmetric rank-one matrices.

## Depends on

- [Expectation of a random matrix](expect.md)

## Expansion

- A page for the bound $\bigl(\mathbb E\,\|\sum_{i=1}^q\varepsilon_i\,y_iy_i^{\mathsf T}\|_2^p\bigr)^{1/p}\le C_0(p+\log d)^{1/2}\max_i\|y_i\|_2\,\|\sum_{i=1}^q y_iy_i^{\mathsf T}\|_2^{1/2}$ for every $p\ge 1$, all vectors $y_1,\dots,y_q\in\mathbb R^d$ and independent signs $\varepsilon_1,\dots,\varepsilon_q$, each $\pm1$ with probability $1/2$, where $C_0$ is an absolute constant (Rudelson–Vershynin, Lemma 3.5 in arXiv:math/0503442v3, used there with $p\ge 1$, from M. Rudelson, *Random vectors in the isotropic position*, *Journal of Functional Analysis* 164(1):60–72, 1999), with the symmetrization step of the proof of their Theorem 3.1.

## Sources

- D. A. Spielman and N. Srivastava, "Graph sparsification by effective resistances", *SIAM Journal on Computing* 40(6):1913–1926, 2011, https://doi.org/10.1137/080734029; read in arXiv:0803.0929v4, Section 3, Lemma 5, for a probability distribution $p$ on a set $\Omega\subseteq\mathbb R^d$ with $\sup_{y\in\Omega}\|y\|_2\le M$. They print the bound as $\min(a,1)$ for every $q$; the form stated here, with $q\ge 2$ and $a<1$, is the case their proof of Theorem 1 uses, where $a\le\varepsilon/2$ (Section 3).
- M. Rudelson and R. Vershynin, "Sampling from large matrices: an approach through geometric functional analysis", *Journal of the ACM* 54(4), Article 21, 2007, https://doi.org/10.1145/1255443.1255449; read in arXiv:math/0503442v3, Theorem 3.1(i), which states this bound under the hypothesis $a<1$. Spielman and Srivastava cite it as Theorem 3.1 of the journal version, which was not read.
