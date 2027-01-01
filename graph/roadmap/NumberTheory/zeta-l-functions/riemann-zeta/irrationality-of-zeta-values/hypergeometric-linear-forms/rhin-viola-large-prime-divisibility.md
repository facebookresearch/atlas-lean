# Large-prime divisibility from the Rhin–Viola factorial ratios

Let $h,i,j,k,l$ be nonnegative integers, and assume $j+k-h$, $k+l-i$, $l+h-j$, $h+i-k$, and $i+j-l$ are also nonnegative. Let $\mathcal O$ be the set of tuples obtained from $(h,i,j,k,l)$ by finite compositions of the following maps, including the empty composition:

$$
\begin{aligned}
(r,s,t,v,w)&\mapsto(s,t,v,w,r),\\
(r,s,t,v,w)&\mapsto(v,t,s,r,w),\\
(r,s,t,v,w)&\mapsto(s+t-w,w+r-t,t,v,w).
\end{aligned}
$$

For $u=(r,s,t,v,w)\in\mathcal O$, put

$$
(e_0,e_1,e_2,e_3,e_4)=(t+v-r,\,v+w-s,\,w+r-t,\,r+s-v,\,s+t-w).
$$

Use the least index $q\in\{0,1,2,3,4\}$ at which $e_q$ is maximal, and read subscripts modulo $5$. Set

$$
M_u=e_q,\qquad N_u=\max\{e_{q+1},\,\min\{e_{q+2},e_{q+3}\},\,e_{q+4}\}.
$$

Let $(M,N)$ be this pair for $(h,i,j,k,l)$ and assume $M_u\le M$ and $N_u\le N$ for every $u\in\mathcal O$. For an integer $n\ge 1$, take $a_n\in\mathbb Q$ and $b_n\in\mathbb Z$ satisfying

$$
\int_0^1\int_0^1\frac{x^{nh}(1-x)^{ni}y^{nk}(1-y)^{nj}}{(1-xy)^{n(i+j-l)+1}}\,dy\,dx=a_n-b_n\zeta(2).
$$

Write $d_m=\operatorname{lcm}(1,\ldots,m)$ for $m\ge 1$, set $d_0=1$, and put $A_n=d_{Mn}d_{Nn}a_n$. Let $p>\sqrt{Mn}$ be prime and set $\omega=n/p-\lfloor n/p\rfloor$. If any of the five cyclic rotations $(h',i',j',k',l')$ of $(h,i,j,k,l)$, including the original tuple, satisfies

$$
\lfloor(i'+j'-l')\omega\rfloor+\lfloor(l'+h'-j')\omega\rfloor<\lfloor h'\omega\rfloor+\lfloor i'\omega\rfloor,
$$

then $A_n\in p\mathbb Z$.

## Depends on

- [The zeta series at integers $k\ge2$](../zeta-series-at-integers.md)

## Proof depends on

- [Cyclic denominator bound for the Rhin–Viola double integral](rhin-viola-cyclic-denominator.md)
- [Rhin–Viola permutation group for $\zeta(2)$](rhin-viola-zeta-two-permutation-group.md)
- [Transcendence of positive even zeta values](../even-zeta-transcendence.md)

## Sources

- G. Rhin and C. Viola, "On a permutation group related to $\zeta(2)$", Acta Arithmetica 77 (1996), doi:10.4064/aa-77-1-23-56, §4, equations (4.1)–(4.6) and Theorem 4.1, pp. 44–46.
