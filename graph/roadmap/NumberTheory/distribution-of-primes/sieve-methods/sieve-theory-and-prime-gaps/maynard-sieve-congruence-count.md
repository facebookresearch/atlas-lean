# Congruence counts in Maynard's sieve

Fix $k\ge 2$ and distinct integer shifts $h_1,\ldots,h_k$. For sufficiently large positive integers $N$, put $D_0=\log\log\log N$ and $W=\prod_{p\le D_0}p$, where $p$ ranges over primes and logarithms are natural. Let $v_0$ be an integer satisfying $\gcd(v_0+h_i,W)=1$ for every $1\le i\le k$. Let $\mathbf d=(d_1,\ldots,d_k)$ and $\mathbf e=(e_1,\ldots,e_k)$ be tuples of positive integers whose respective products are squarefree and coprime to $W$. Set $L_i=\operatorname{lcm}(d_i,e_i)$. If the $L_i$ are pairwise coprime, the integers $n$ satisfying $n\equiv v_0\pmod W$ and $L_i\mid n+h_i$ for all $i$ form one residue class modulo $q=W\prod_{i=1}^k L_i$. Their number in $[N,2N)$ is $N/q+O(1)$, with an absolute implied constant. If the $L_i$ are not pairwise coprime, there are no such integers.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Maynard, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), 383–413, doi:10.4007/annals.2015.181.1.7, arXiv:1311.4600v3, Section 5, proof of Lemma 5.1, equations (5.1)–(5.2).
