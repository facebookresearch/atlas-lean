# Global mean distance drift of reflection-coupled Euler steps

Let $d\ge 1$ be an integer, and use the Euclidean norm $\|\cdot\|_2$ and inner product $\langle\cdot,\cdot\rangle$ on $\mathbb R^d$. Suppose $b:\mathbb R^d\to\mathbb R^d$ satisfies, for constants $\ell>0$ and $J\ge 0$ and all $u,v\in\mathbb R^d$,

$$
\|b(u)-b(v)\|_2\le \ell\|u-v\|_2,\qquad \langle u-v,b(u)-b(v)\rangle\le J\|u-v\|_2^2.
$$

For any $s>0$ and $x,y\in\mathbb R^d$, let $(X',Y')$ have the reflection coupling with maximal coalescence of the Gaussian laws with means $x+sb(x)$ and $y+sb(y)$ and common covariance $sI_d$, where $I_d$ is the identity matrix. When the means coincide, use the same Gaussian sample for both coordinates. Set $r=\|x-y\|_2$ and $\beta(x,y)=\mathbb E[\|X'-Y'\|_2-r]$, with expectation under this coupling. Then

$$
\beta(x,y)\le sr\min\!\left\{\ell, J+\frac{s\ell^2}{2}\right\}.
$$

## Depends on

- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)

## Proof depends on

- [Distance after one reflection-maximal Gaussian step](reflection-maximal-gaussian-step-distance-bounds.md)

## Sources

- A. Eberle and M. B. Majka, *Quantitative contraction rates for Markov chains on general state spaces*, Electronic Journal of Probability 24 (2019), paper no. 26, doi:10.1214/19-EJP287; arXiv:1808.07033v1, §2.4, Lemma 2.7(iv), and §6, (6.7)–(6.9).
