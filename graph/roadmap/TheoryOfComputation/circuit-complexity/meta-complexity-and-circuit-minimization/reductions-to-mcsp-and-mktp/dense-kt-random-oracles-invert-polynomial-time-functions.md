# Dense KT-random oracles invert polynomial-time functions

Any dense oracle that contains only strings of high KT complexity lets a randomized polynomial-time machine invert every polynomial-time computable function on a noticeable fraction of inputs. Inversion also works with an MKTP or an MCSP oracle, so both invert one-way functions.

**Theorem.** Let $L$ be a language containing at least $2^n/n^k$ strings of each length $n$, for some $k$, such that for some $\varepsilon>0$ every $x\in L$ has $\mathrm{KT}(x)\ge|x|^{\varepsilon}$. Let $f(y,x)$ be computable uniformly in time polynomial in $|x|$ and length-preserving for every fixed $y$: $f(y,\cdot)$ maps $\{0,1\}^n$ to $\{0,1\}^n$ for every $n$. Then there are a polynomial-time probabilistic oracle Turing machine $N$ and a polynomial $q$ such that for every $n$ and every $y$

$$\Pr_{|x|=n,\ s}\left[f\bigl(y,N^{L}(y,f(y,x),s)\bigr)=f(y,x)\right]\ge\frac{1}{q(n)},$$

where $x$ is uniform on $\{0,1\}^n$ and $s$ denotes the internal coins of $N$.

The set $R_{\mathrm{KT}}$ of KT-random strings is such a set $L$ and is decidable in polynomial time with an MKTP oracle; Allender and Das note that the theorem can likewise be used with an MCSP oracle. In circuit form: there is a polynomial-time probabilistic machine $M$ with an MKTP oracle such that for every circuit $C$ on $n$ input bits, $\Pr_{\sigma}[C(M(C,C(\sigma)))=C(\sigma)]\ge 1/\mathrm{poly}(n)$.

## Depends on

- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)

## Proof depends on

- [Oracle distinguishers for the HILL generator yield oracle inverters](oracle-distinguishers-for-the-hill-generator-yield-inverters.md)
- [Dense oracles of KT-random strings distinguish polynomial-time length-doubling generators](dense-kt-random-oracles-distinguish-length-doubling-generators.md)
- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)

## Sources

- Eric Allender, Bireswar Das, "Zero Knowledge and Circuit Minimization", *Information and Computation* 256, 2017, https://doi.org/10.1016/j.ic.2017.04.004 (Theorem 1).
- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994 (Theorem 24 and Lemma 25 in the ECCC TR02-028 revision 1 edition, cited as Theorem 45 of the journal version by Allender and Das), under the convention stated before Theorem 24 in Section 5 that $f(y,\cdot)$ is length-preserving for every fixed $y$; Allender and Das quote Theorem 45 without that convention.
- Eric Allender, Joshua A. Grochow, Dieter van Melkebeek, Cristopher Moore, Andrew Morgan, "Minimum Circuit Size, Graph Isomorphism, and Related Problems", *SIAM Journal on Computing* 47(4), 2018, https://doi.org/10.1137/17m1157970, arXiv:1710.09806v1 (Lemma 1).
