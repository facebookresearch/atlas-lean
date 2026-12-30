# Basic denominator bound for the Rhin–Viola double integral

Let $h,i,j,k,l$ be nonnegative integers and put

$$
I(h,i,j,k,l)=\int_0^1\int_0^1\frac{x^h(1-x)^i y^k(1-y)^j}{(1-xy)^{i+j-l+1}}\,dy\,dx.
$$

For an integer $m\ge 1$, let $d_m=\operatorname{lcm}(1,\ldots,m)$, and set $d_0=1$. Define the nonnegative integers

$$
\begin{aligned}
M_0&=\max\{k+l-i,\,l+h-j,\,i+j-l\},\\
N_0&=\max\{j+k-h,\,\min\{k+l-i,\,l+h-j\},\,h+i-k\}.
\end{aligned}
$$

Then $I(h,i,j,k,l)=a-b\zeta(2)$ for some $a\in\mathbb Q$ and $b\in\mathbb Z$ with $d_{M_0}d_{N_0}a\in\mathbb Z$.

## Depends on

- [The zeta series at integers $k\ge2$](../zeta-series-at-integers.md)

## Proof depends on

- [Rhin–Viola permutation group for $\zeta(2)$](rhin-viola-zeta-two-permutation-group.md)

## Sources

- G. Rhin and C. Viola, "On a permutation group related to $\zeta(2)$", Acta Arithmetica 77 (1996), doi:10.4064/aa-77-1-23-56, §2, Theorem 2.1 and its proof, pp. 29–31.
