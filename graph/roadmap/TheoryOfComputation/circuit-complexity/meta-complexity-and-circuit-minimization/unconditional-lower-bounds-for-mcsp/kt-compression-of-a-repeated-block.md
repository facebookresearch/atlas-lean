# KT compression of a repeated block

Fix an efficient universal random-access Turing machine $U$. Its symbol-output complexity $\mathrm{KT}(x)$ is the minimum of $|d|+t$ over descriptions $d$ that let $U$ return each bit of $x$, and then the end marker on index $|x|+1$, within $t$ steps per query.

Let $\rho_1,\ldots,\rho_m$ be binary strings of the same positive length $v$, and put $n=mv$. If $\rho_i=\rho_j$ for some distinct $i,j$, then

$$
\mathrm{KT}(\rho_1\cdots\rho_m)\le (m-1)v+O(\log n).
$$

## Proof idea

One copy of the repeated block can be omitted. The other $m-1$ blocks supply the bits, with $O(\log n)$ overhead for addressing and $O(\log n)$ time to answer each bit query. The time is part of the bound, not just a constraint on decompression. Footnote 7 notes that polylogarithmic access time on a slower universal machine yields only a deterministic size bound of $n^2/\mathrm{polylog}(n)$.

## Depends on

- [KT complexity and the minimum KT problem](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §4, Definition 24, property 2 in the proof of Theorem 26 and footnote 7.
- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek and Detlef Ronneburger, [“Power from Random Strings”](https://doi.org/10.1137/050628994), *SIAM Journal on Computing* 35 (2006), Proposition 5 and Definition 6 (linear simulation overhead for two-tape machines).
