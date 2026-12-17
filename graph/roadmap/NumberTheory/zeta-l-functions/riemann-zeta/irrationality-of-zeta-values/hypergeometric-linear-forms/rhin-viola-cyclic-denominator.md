# Cyclic denominator bound for the Rhin–Viola double integral

For nonnegative integers $h,i,j,k,l$, set

$$
I(h,i,j,k,l)=\int_0^1\int_0^1\frac{x^h(1-x)^i y^k(1-y)^j}{(1-xy)^{i+j-l+1}}\,dy\,dx.
$$

Write $d_m=\operatorname{lcm}(1,\ldots,m)$ for $m\ge 1$ and $d_0=1$. Let

$$
(e_0,e_1,e_2,e_3,e_4)=(j+k-h,\,k+l-i,\,l+h-j,\,h+i-k,\,i+j-l).
$$

Read subscripts on $e$ modulo $5$. For any index $s\in\{0,1,2,3,4\}$ at which $e_s$ is maximal, set

$$
M=e_s,\qquad N=\max\{e_{s+1},\,\min\{e_{s+2},e_{s+3}\},\,e_{s+4}\}.
$$

The nonnegative pair $(M,N)$ is independent of the maximizing index, and there exist $a\in\mathbb Q$ and $b\in\mathbb Z$ such that $I(h,i,j,k,l)=a-b\zeta(2)$ and $d_Md_Na\in\mathbb Z$.

## Depends on

- [The zeta series at integers $k\ge2$](../zeta-series-at-integers.md)

## Proof depends on

- [Basic denominator bound for the Rhin–Viola double integral](rhin-viola-basic-denominator.md)
- [Rhin–Viola permutation group for $\zeta(2)$](rhin-viola-zeta-two-permutation-group.md)

## Sources

- G. Rhin and C. Viola, "On a permutation group related to $\zeta(2)$", Acta Arithmetica 77 (1996), doi:10.4064/aa-77-1-23-56, §2, equation (2.9) and Theorem 2.2, pp. 32–34.
