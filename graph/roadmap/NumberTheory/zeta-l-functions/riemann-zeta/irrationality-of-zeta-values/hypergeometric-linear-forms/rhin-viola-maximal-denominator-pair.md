# A maximal denominator pair in the Rhin–Viola permutation orbit

Let $h,i,j,k,l$ be nonnegative integers such that $j+k-h$, $k+l-i$, $l+h-j$, $h+i-k$, and $i+j-l$ are nonnegative. Let $\mathcal O$ consist of all tuples obtained from $(h,i,j,k,l)$ by finite compositions of the following maps, including the empty composition:

$$
\begin{aligned}
(r,s,t,v,w)&\mapsto(s,t,v,w,r),\\
(r,s,t,v,w)&\mapsto(v,t,s,r,w),\\
(r,s,t,v,w)&\mapsto(s+t-w,w+r-t,t,v,w).
\end{aligned}
$$

For each $u=(r,s,t,v,w)\in\mathcal O$, set

$$
(e_0,e_1,e_2,e_3,e_4)=(t+v-r,\,v+w-s,\,w+r-t,\,r+s-v,\,s+t-w).
$$

Let $q$ be the least index in $\{0,1,2,3,4\}$ at which $e_q$ is maximal. With subscripts read modulo $5$, put

$$
M_u=e_q,\qquad N_u=\max\{e_{q+1},\,\min\{e_{q+2},e_{q+3}\},\,e_{q+4}\}.
$$

There exists $v\in\mathcal O$ such that $M_u\le M_v$ and $N_u\le N_v$ for every $u\in\mathcal O$.

## Depends on

None.

## Proof depends on

- [Cyclic denominator bound for the Rhin–Viola double integral](rhin-viola-cyclic-denominator.md)
- [Rhin–Viola permutation group for $\zeta(2)$](rhin-viola-zeta-two-permutation-group.md)

## Sources

- G. Rhin and C. Viola, "On a permutation group related to $\zeta(2)$", Acta Arithmetica 77 (1996), doi:10.4064/aa-77-1-23-56, §3, Remark 3.1 and Lemma 3.1, pp. 41–42.
