# An encoded variable determines a unique endomorphism

Suppose the jointly distributed finite-support variables $(\mathbf A,U)$ satisfy $\operatorname{end}_{1,2}(\mathbf A,U)$. Fix a finite abelian group $G$, written additively, and bijections $\theta_i:\operatorname{supp}(A_i)\to G$ for all $i\in E$, where the support of a variable is its set of positive-probability values. Assume these bijections are an abelian group labeling: for every $r\in\{12,13,23,123\}$, the following equality holds almost surely, with the sum taken over the digits of the label $r$:

$$
\theta_r(A_r)=\sum_{i\text{ a digit of }r}\theta_i(A_i).
$$

Then there is exactly one pair consisting of an additive map $g:G\to G$ and a bijection $\phi:\operatorname{supp}(U)\to G$ such that

$$
\phi(U)=\theta_1(A_1)-g\bigl(\theta_2(A_2)\bigr)
$$

almost surely. Additivity means $g(x+y)=g(x)+g(y)$ for every $x,y\in G$.

## Depends on

- [The Fano–non-Fano condition](fano-non-fano-condition.md)
- [The conditional independence predicate for an endomorphism](endomorphism-encoding-predicate.md)

## Proof depends on

- [The triple recoverability and independence condition](tri-condition.md)

## Sources

- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication", IEEE Transactions on Information Theory 69 (2023), 3493–3510, doi:10.1109/TIT.2023.3247570; arXiv:2205.11461v3, Section II, equation (3), p. 4, and Section III.B, Proposition 14, pp. 8–9.
