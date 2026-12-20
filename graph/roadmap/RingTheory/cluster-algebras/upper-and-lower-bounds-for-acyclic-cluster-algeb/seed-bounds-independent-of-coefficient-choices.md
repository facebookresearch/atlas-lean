# The seed bounds are independent of coefficient choices along a fixed mutation word

Let $n\ge 1$ be an integer, let $\mathbb P$ be a torsion-free abelian group written multiplicatively, and let $\Sigma$ be a rank-$n$ BFZ seed in the ambient field $F$ over $\mathbb P$. Let $m\ge 0$ be an integer and let $(k_1,\ldots,k_m)$ be a word in $\{1,\ldots,n\}$. Suppose two chains of BFZ seeds in $F$ over $\mathbb P$ both start at $\Sigma$ and mutate in direction $k_j$ at step $j$, for every $1\le j\le m$. Write $S$ and $T$ for their ending seeds.

Then $U(S)=U(T)$ and $L(S)=L(T)$ as subrings of $F$, where $U$ denotes the one-step upper bound and $L$ the one-step lower bound over $\mathbb Z[\mathbb P]$. No coprimality or total mutability is assumed. For $m=0$ the ending seeds are both $\Sigma$.

## Depends on

- [Mutation of a BFZ seed](mutation-of-a-bfz-seed.md)
- [The upper bound from the adjacent Laurent rings](seed-laurent-intersection.md)
- [The lower bound from one-step exchange variables](one-step-lower-bound.md)

## Proof depends on

- [Matrix mutation](../seed-mutation-and-the-laurent-phenomenon/matrix-mutation.md), for the change of the exponents in the ratio comparison.
- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md), for the exchange polynomials and the adjacent cluster variables.

## Proof

At corresponding steps the two matrices agree, since matrix mutation is determined by the previous matrix and the direction. Write $B=(b_{\ell i})$ for this common matrix, $x_i,y_i$ for the corresponding cluster variables, and $p_i^\pm,q_i^\pm$ for the two coefficient pairs in direction $i$. All indices run from $1$ to $n$. We maintain the relations

$$
y_i=c_i x_i,\qquad
\frac{q_i^+/q_i^-}{p_i^+/p_i^-}=\prod_{\ell=1}^n c_\ell^{-b_{\ell i}}
\qquad(c_i\in\mathbb P).
$$

They hold at the initial seed with every $c_i=1$. Write $[u]_+=\max(u,0)$ for an integer $u$. The ratio identity implies that, for each $i$, there is an $a_i\in\mathbb P$ such that

$$
q_i^\varepsilon=a_i p_i^\varepsilon\prod_{\ell=1}^n c_\ell^{-[\varepsilon b_{\ell i}]_+}
\qquad(\varepsilon\in\{+1,-1\}),
$$

where the superscript $\varepsilon$ selects the positive or negative coefficient. Indeed, the values of $a_i$ obtained by solving the two equations agree by the ratio identity and $[u]_+-[-u]_+=u$. Substituting $y_\ell=c_\ell x_\ell$ shows that the two terms of the exchange polynomial in direction $i$ are each scaled by $a_i$. Thus the one-step exchange variables $x_i^*$ and $y_i^*$ satisfy $y_i^*=(a_i/c_i)x_i^*$.

If the next mutation is in direction $k$, the new scaling factors are $c_k'=a_k/c_k$ and $c_i'=c_i$ for $i\ne k$. Write $B'=(b'_{\ell i})=\mu_k(B)$ and use primes for the new coefficient pairs. In direction $k$ the coefficient ratios invert and the matrix column changes sign. Since $b_{kk}=b'_{kk}=0$, the ratio identity holds with the new scaling factors. For $i\ne k$, set $t=b_{ki}$ and take $s=1$ if $t\ge 0$ and $s=-1$ otherwise. Equation (1.5) multiplies the ratio of ratios by $(q_k^s/p_k^s)^t$, so the new ratio of ratios is

$$
\frac{q_i^{\prime +}/q_i^{\prime -}}{p_i^{\prime +}/p_i^{\prime -}}
=\left(\frac{a_k}{c_k}\right)^t
\prod_{\ell\ne k} c_\ell^{-b_{\ell i}-t[s b_{\ell k}]_+}
=\prod_{\ell=1}^n (c_\ell')^{-b'_{\ell i}}.
$$

The last equality uses $b'_{ki}=-t$ and $b'_{\ell i}=b_{\ell i}+t[s b_{\ell k}]_+$ for $\ell\ne k$. This completes the induction.

At the ending seeds, both the cluster variables and their one-step exchange partners therefore agree up to units of $\mathbb Z[\mathbb P]$. The two lower bounds have the same generated subring. The initial Laurent rings and the corresponding adjacent Laurent rings agree one by one, so their intersections, the two upper bounds, also agree.

## Sources

- A. Berenstein, S. Fomin, and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), *Duke Mathematical Journal* 126 (2005), 1–52. In arXiv:math/0305434v3, the paragraph following Definition 1.3 in §1.2, p. 4, states independence for both bounds at the end of a fixed word; equations (1.4)–(1.5) give the mutation rules. See also §1.3, Definition 1.10, p. 6, for the lower bound and §4, Lemma 4.1 and equation (4.2), p. 25, for the adjacent Laurent rings.
