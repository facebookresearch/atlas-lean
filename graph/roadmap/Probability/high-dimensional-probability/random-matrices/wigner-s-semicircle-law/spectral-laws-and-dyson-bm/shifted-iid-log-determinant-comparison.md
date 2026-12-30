# Log-determinant comparison for shifted i.i.d. matrices

Let $(X_{ij})_{i,j\ge 1}$ and $(Y_{ij})_{i,j\ge 1}$ be arrays of complex random variables on a common probability space. The entries within each array are independent and identically distributed, and

$$
  \mathbb E X_{11}=\mathbb E Y_{11}=0,\qquad
  \mathbb E|X_{11}|^2=\mathbb E|Y_{11}|^2=1.
$$

The two arrays need not be independent of one another. For each integer $n\ge 1$, write $A_n=n^{-1/2}(X_{ij})_{1\le i,j\le n}$ and $B_n=n^{-1/2}(Y_{ij})_{1\le i,j\le n}$. For each fixed $z\in\mathbb C$, with probability one both $A_n-zI_n$ and $B_n-zI_n$ are invertible for all sufficiently large $n$, and

$$
  \frac{1}{n}\log|\det(A_n-zI_n)|-\frac{1}{n}\log|\det(B_n-zI_n)|\longrightarrow 0.
$$

Here $I_n$ is the identity matrix and $\log$ is the natural logarithm. The probability-one event in this statement may depend on $z$.

## Proof depends on

- [Empirical spectral distribution of a complex matrix](complex-matrix-empirical-spectral-distribution.md), for the deterministic Gram-matrix convergence condition in Proposition 2.2.
- The product-of-distances identity (11), the polynomial least-singular-value bound in Lemma 4.1, and the middle and initial row estimates in Lemmas 4.2 and 4.3 of the source below. Section 5 controls the middle block by row norms and concentration for distance to a subspace; §6 begins the initial-block comparison by expressing the row volume as a rectangular Gram determinant.

## Proof outline

Apply Proposition 2.2 with zero deterministic base matrix. At the fixed shift $z$, the deterministic Gram matrix in its almost-sure hypothesis is $|z|^2I_n$, whose empirical spectral distribution is the point mass at $|z|^2$ for every $n$. The shift can be absorbed before normalization as the deterministic matrix $-\sqrt n\,zI_n$, which satisfies the size hypothesis of Lemma 4.1. That lemma gives eventual invertibility and an eventual inverse-polynomial lower bound on each shifted matrix's least singular value.

For either normalized shifted matrix, let $d_i$ be the Euclidean distance of its $i$th row to the span of the preceding rows, using the zero subspace for the first row. Equation (11) writes the normalized log-determinant as $n^{-1}\sum_{i=1}^n\log d_i$. Each distance lies between the least and largest singular values of the full matrix. The largest singular value is eventually at most polynomial almost surely: it is bounded by the Hilbert–Schmidt norm, whose square has expectation $n(1+|z|^2)$, so Markov's inequality and Borel–Cantelli apply, for example at norm threshold $n^2$. Thus the final $\lceil n^{0.99}\rceil$ rows contribute $O(n^{-0.01}\log n)$ almost surely.

For any $\varepsilon>0$, take $0<\delta<1/2$ sufficiently small for the two row estimates. Lemma 4.2 bounds the normalized sum of absolute log-distances in the middle block, from roughly $(1-\delta)n$ to $n-n^{0.99}$, by $O(\varepsilon)$ eventually almost surely for each matrix. Lemma 4.3 bounds the difference of the two normalized sums in the initial block by $O(\varepsilon)$ eventually on an event of probability at least $1-O(\varepsilon)$. Rounding the cutoffs changes at most a bounded number of terms, each of size $O(\log n)$ before division by $n$. For any fixed positive threshold on the absolute limsup of the difference, letting $\varepsilon$ tend to zero makes the probability of exceeding that threshold zero. This gives the claimed almost-sure convergence.

## Sources

- Terence Tao and Van Vu, with an appendix by Manjunath Krishnapur, *Random matrices: Universality of ESDs and the circular law*, Ann. Probab. 38 (2010), 2023–2065 ([published article](https://doi.org/10.1214/10-AOP534); [arXiv manuscript](https://arxiv.org/pdf/0807.4898)). Proposition 2.2 and equation (11), p. 14; §4 and Lemmas 4.1–4.3, pp. 22–24; §5 and the opening of §6, pp. 25–28.

## Remarks

Section, result, and page numbers above refer to the arXiv preprint of the published article.
