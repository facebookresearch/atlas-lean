# Equal MKTP subfunctions give short conditional descriptions

Let $n=mv$, with $m\ge2$ and $v\ge1$, and leave the first of $m$ consecutive $v$-bit blocks free. Write $r=r_2\cdots r_m$ for any setting of the other blocks, and write $r'=r'_2\cdots r'_m$ for another such setting. For the efficient universal machine $U$, let $K_U$ be plain, time-unbounded bitwise description length. Suppose $K_U(r')\ge n-v-1$.

For the universal constant $c$ of the source proof set $\theta=n-v+c\log_2 n$. Write $f_r(a)=1$ if and only if $\mathrm{KT}(ar)\le\theta$, for $a\in\{0,1\}^v$. If $f_r=f_{r'}$, then for every $j=2,\ldots,m$,

$$
K_U(r_j\mid r')\le 2c\log_2 n+1.
$$

## Proof idea

Plug $r_j$ into the free block. A repeated block makes $r_jr$ a yes-instance. Equality of the two subfunctions makes $r_jr'$ a yes-instance as well. On the same machine $K_U(x)\le\mathrm{KT}(x)$: every timed description already supplies the correct symbols, including the end marker. The paper applies symmetry of information and the lower bound on $K_U(r')$ to bound the conditional description length of $r_j$.

## Depends on

- [KT complexity and the minimum KT problem](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)
- [Conditional bitwise description length](conditional-bitwise-description-length.md)
- [Number of subfunctions on a block](block-subfunction-count.md)

## Proof depends on

- [KT compression of a repeated block](kt-compression-of-a-repeated-block.md)
- [Symmetry of information at a block boundary](symmetry-of-information-at-a-block-boundary.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §4, properties 1 and 2 and Lemma 28.
