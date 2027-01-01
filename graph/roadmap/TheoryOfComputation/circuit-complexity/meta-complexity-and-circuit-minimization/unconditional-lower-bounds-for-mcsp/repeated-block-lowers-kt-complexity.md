# A repeated block lowers KT complexity

Let $\mathrm{KT}$ be [KT complexity](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md), defined with the fixed efficient universal machine $U$ and the symbol-output convention, and let logarithms be to base $2$. There is a constant $c_0$ such that the following holds for all positive integers $m\ge2$ and $v$, with $n=mv$. If $\rho_1,\dots,\rho_m\in\{0,1\}^v$ and $\rho_i=\rho_j$ for some $i\ne j$, then the concatenation $\rho_1\rho_2\cdots\rho_m\in\{0,1\}^n$ satisfies

$$
\mathrm{KT}(\rho_1\rho_2\cdots\rho_m)\le(m-1)v+c_0\log n.
$$

## Remarks

The source's claims beyond the statement above. Cheraghchi, Hirahara, Myrisiotis and Yoshida (property 2 in the proof of Theorem 26, and footnote 7) note that each bit of the concatenation is obtained in time $O(\log n)$ from the other $m-1$ blocks and the index of the repeated block, which uses the efficiency of the universal machine; with a universal machine that needs time polylogarithmic in $n$ per bit, their argument gives a branching-program lower bound of $n^2/\mathrm{polylog}(n)$ for MKTP.

## Depends on

- [KT complexity and the minimum KT problem MKTP](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, LIPIcs 187, paper 23, https://doi.org/10.4230/LIPIcs.STACS.2021.23 (Section 4, property 2 in the proof of Theorem 26, and footnote 7; Definition 24 for KT).
