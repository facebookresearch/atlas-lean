# The erasing PD0L encoding of a Fractran program

Write a Fractran program $F$ as a list $n_1/d,\ldots,n_k/d$ with common denominator $d\ge 1$. For $0\le i<d$, let $j(i)$ be the first index $j$ for which $d\mid i n_j$, undefined if there is no such index. Let $X=\iota^{d-1}$, where $\iota$ is a padding letter; the power zero denotes the empty word $\varepsilon$.

The system has alphabet $\{s,\iota,a,A,b,B\}$, seed $s$, and the cycle of morphisms $h_0,\ldots,h_{d-1}$. At phase $i$ the seed, padding, and two lowercase letters have the following images:

$$
\begin{aligned}
h_i(s)&=sX aab X, & h_i(\iota)&=\varepsilon,\\
h_i(a)&=\begin{cases}AX&i=d-1,\\ \varepsilon&i\ne d-1,\end{cases} & h_i(b)&=B\iota^{d-1-i}.
\end{aligned}
$$

If $j=j(i)$ exists, set $h_i(A)=a^{n_j}$ and $h_i(B)=a^{i n_j/d}bX$. If $j(i)$ is undefined, set $h_i(A)=h_i(B)=\varepsilon$. These rules define the morphisms on all words by concatenation.

## Depends on

- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)
- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)

## Proof depends on

None.

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Definition 3.1, equations (3)–(8). Here $\iota$ denotes the source's padding symbol.
