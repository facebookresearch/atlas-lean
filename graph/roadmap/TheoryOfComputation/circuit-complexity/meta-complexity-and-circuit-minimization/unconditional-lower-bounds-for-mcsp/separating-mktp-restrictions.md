# Extending a family of distinguishable MKTP restrictions

Let $n=mv$ be sufficiently large, with $v=4c\log_2 n+4$ an integer and $c>0$ the universal constant in the MKTP block estimate. Leave the first $v$-bit block free. For a binary string $r$ fixing the remaining $m-1$ blocks, write $f_r(a)=1$ if and only if $\mathrm{KT}(ar)\le n-v+c\log_2 n$. Put

$$
R=\{r\in\{0,1\}^{n-v}:K_U(r)\ge n-v-1\},
$$

where $K_U$ is time-unbounded bitwise complexity on the same machine. For every $P\subseteq R$ of size less than $2^{n/3-1}$ there is an $r\in R$ for which $f_r\ne f_{r'}$ for every $r'\in P$.

## Proof idea

Choose the $m-1$ fixed blocks independently and uniformly. For a fixed $r'\in R$, a collision requires every block to have a conditional description of length at most $v/2-1$ given $r'$. Counting those descriptions bounds the collision probability by $2^{-(n-v)/2}\le2^{-n/3}$ for sufficiently large $n$. At most half of the settings lie outside $R$, by counting short descriptions. The union bound gives a total probability at most $1/2+|P|2^{-n/3}<1$.

## Depends on

- [KT complexity and the minimum KT problem](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)
- [Number of subfunctions on a block](block-subfunction-count.md)

## Proof depends on

- [Equal MKTP subfunctions give short conditional descriptions](equal-mktp-subfunctions-give-short-descriptions.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §4, counting argument following Lemma 28 and Corollary 29.
