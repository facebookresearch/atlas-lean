# Exponentially many subfunctions of threshold MKTP

For an efficient universal machine, let $f:\{0,1\}^n\to\{0,1\}$ test whether $\mathrm{KT}(x)\le\theta$. Take the universal constant $c>0$ of the block estimate, set $v=4c\log_2 n+4$, and suppose $v$ and $m=n/v$ are positive integers. Partition the input into $m$ consecutive blocks of length $v$. The threshold is

$$
\theta=n-v+c\log_2 n=n-3c\log_2 n-4.
$$

For every block $V_i$, the number $c_i(f)$ of different functions left on $V_i$ by fixing all other blocks is $2^{\Omega(n)}$. The proof gives $c_i(f)\ge2^{n/3-1}$ for sufficiently large $n$.

## Proof idea

For the first block, start with the empty family of restrictions. As long as it has fewer than $2^{n/3-1}$ members, Corollary 29 supplies another restriction whose subfunction differs from all the previous ones. The proof treats the first block and applies the same argument to each block. It uses neither a pseudorandom generator nor a hitting set generator.

## Depends on

- [KT complexity and the minimum KT problem](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)
- [Number of subfunctions on a block](block-subfunction-count.md)

## Proof depends on

- [Extending a family of distinguishable MKTP restrictions](separating-mktp-restrictions.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §4, Theorem 26 and its proof after Corollary 29.
