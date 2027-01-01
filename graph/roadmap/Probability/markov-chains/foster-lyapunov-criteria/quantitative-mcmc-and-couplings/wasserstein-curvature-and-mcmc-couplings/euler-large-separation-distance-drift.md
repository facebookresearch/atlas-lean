# Mean distance drift at large separation for reflection-coupled Euler steps

Let $d\ge 1$ be an integer, and use the Euclidean norm $\|\cdot\|_2$ and inner product $\langle\cdot,\cdot\rangle$ on $\mathbb R^d$. Suppose $b:\mathbb R^d\to\mathbb R^d$ satisfies $\|b(u)-b(v)\|_2\le \ell\|u-v\|_2$ for all $u,v\in\mathbb R^d$, with $\ell>0$. Assume also that there are $K>0$ and $R>0$ such that

$$
\langle u-v,b(u)-b(v)\rangle\le -K\|u-v\|_2^2
\qquad\text{whenever }\|u-v\|_2\ge R.
$$

For any $s>0$ and $x,y\in\mathbb R^d$ with $r=\|x-y\|_2\ge R$, let $(X',Y')$ have the reflection coupling with maximal coalescence of the Gaussian laws with means $x+sb(x)$ and $y+sb(y)$ and common covariance $sI_d$, where $I_d$ is the identity matrix. When the means coincide, use the same Gaussian sample for both coordinates. Writing $\beta(x,y)=\mathbb E[\|X'-Y'\|_2-r]$ for the mean distance increment under this coupling, one has

$$
\beta(x,y)\le -\left(K-\frac{s\ell^2}{2}\right)sr.
$$

## Depends on

- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)

## Proof depends on

- [Distance after one reflection-maximal Gaussian step](reflection-maximal-gaussian-step-distance-bounds.md)

## Sources

- A. Eberle and M. B. Majka, *Quantitative contraction rates for Markov chains on general state spaces*, Electronic Journal of Probability 24 (2019), paper no. 26, doi:10.1214/19-EJP287; arXiv:1808.07033v1, §2.4, Lemma 2.7(v), and §6, (6.7) and (6.10).
