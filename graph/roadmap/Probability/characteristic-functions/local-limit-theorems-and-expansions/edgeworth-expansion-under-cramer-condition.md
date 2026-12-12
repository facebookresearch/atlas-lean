# Edgeworth expansion under Cramér's condition

Under Cramér's condition on the characteristic function and k finite moments, the distribution function of a normalized i.i.d. sum has an asymptotic expansion in powers of n^{-1/2} with cumulant polynomials, uniformly in x.

**Theorem (Cramér; Esseen).** Let $X_1,X_2,\dots$ be independent identically distributed with $EX_1=0$, $EX_1^2=1$ and $E|X_1|^k<\infty$ for some integer $k\ge3$, and suppose Cramér's condition

$$
\limsup_{|t|\to\infty}\big|Ee^{itX_1}\big|<1 .
$$

Let $F_n(x)=P(S_n/\sqrt n\le x)$ with $S_n=X_1+\dots+X_n$. Then, uniformly in $x\in\mathbb{R}$,

$$
F_n(x)=\Phi(x)+\sum_{j=1}^{k-2}n^{-j/2}P_j(x)\varphi(x)+o\big(n^{-(k-2)/2}\big),
$$

where $\Phi,\varphi$ are the standard normal distribution function and density and each $P_j$ is a polynomial whose coefficients depend only on the cumulants $\kappa_3,\dots,\kappa_{j+2}$ of $X_1$; for example $P_1(x)=-\kappa_3(x^2-1)/6$.

## Expansion

The expansion of $\log\phi(t/\sqrt n)$ to order $k$ gives the formal Edgeworth series $e^{-t^2/2}(1+\sum_jn^{-j/2}\tilde P_j(it))$ of characteristic functions; Fourier inversion of each term yields $P_j(x)\varphi(x)$. Apply Esseen's smoothing inequality with $G$ the expansion and $T=c\,n^{(k-2)/2}$: the term $24m/(\pi T)$ is $O(c^{-1}n^{-(k-2)/2})$; the integral over $|t|\le\delta\sqrt n$ is $o(n^{-(k-2)/2})$ by Taylor expansion, and over $\delta\sqrt n\le|t|\le T$ it is exponentially small by Cramér's condition. Hence $\limsup_nn^{(k-2)/2}\sup_x|F_n-\text{expansion}|\le C/c$ for every $c>0$, and letting $c\to\infty$ gives the little-o remainder. Pages needed: cumulants and the polynomials $P_j$, and the smoothing inequality.

## Depends on

- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Berry–Esseen theorem](../../central-limit-theorems/berry-esseen-theorem/berry-esseen-bound/berry-esseen.md)

## Proof depends on

- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Berry–Esseen theorem](../../central-limit-theorems/berry-esseen-theorem/berry-esseen-bound/berry-esseen.md)
- [Esseen's smoothing inequality](esseen-smoothing-inequality.md)

## Sources

- H. Cramér, On the composition of elementary errors, Scandinavian Actuarial Journal 1928 (1928), 13-74, <https://doi.org/10.1080/03461238.1928.10416862>
- C.-G. Esseen, Fourier analysis of distribution functions. A mathematical study of the Laplace-Gaussian law, Acta Mathematica 77 (1945), 1-125, <https://doi.org/10.1007/BF02392223>
- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik und ihrer Grenzgebiete 82, Springer (1975), Chapter VI (Asymptotic Expansions in the Central Limit Theorem), <https://doi.org/10.1007/978-3-642-65809-9>
