# MKTP has exponentially many subfunctions on logarithmic blocks

Let $\mathrm{KT}$ and $\mathrm{MKTP}[\theta]$ be as on [KT complexity and the minimum KT problem MKTP](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md), with the fixed efficient universal machine $U$, and let logarithms be to base $2$. There is a constant $\kappa>0$ with the following property. Let $m\ge3$ and $v$ be positive integers with $v\ge4\kappa\log n+4$, where $n=mv$. Let $V_i=\{(i-1)v+1,\dots,iv\}$ for $i=1,\dots,m$ be the consecutive blocks of $v$ positions, let $\theta=n-v+\kappa\log n$, and let $f:\{0,1\}^n\to\{0,1\}$ be $\mathrm{MKTP}[\theta]$ on $n$-bit strings, that is, $f(x)=1$ exactly when $\mathrm{KT}(x)\le\theta$. Then for every $i\in\{1,\dots,m\}$ the [number of subfunctions](number-of-subfunctions-on-a-block.md) of $f$ on $V_i$ satisfies

$$
c_{V_i}(f)\ge2^{n/3-1}.
$$

The source calls the constant $c$, takes $v=4\kappa\log n+4$, so that $\theta=n-3\kappa\log n-4$, and states the bound as $c_i(f)=2^{\Omega(n)}$; its proof gives $2^{n/3-1}$ for every $v\ge4\kappa\log n+4$ once $n\ge3v$, that is, $m\ge3$.

## Depends on

- [KT complexity and the minimum KT problem MKTP](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)
- [Number of subfunctions on a block of variables](number-of-subfunctions-on-a-block.md)

## Proof depends on

- [Symmetry of information for Kolmogorov complexity](symmetry-of-information-for-kolmogorov-complexity.md)
- [A repeated block lowers KT complexity](repeated-block-lowers-kt-complexity.md)
- [Most strings are incompressible](../../../computability/kolmogorov-complexity/incompressible-strings-and-kolmogorov-complexity/card-compressible-lt.md)
- [Optimality (the invariance theorem)](../../../computability/kolmogorov-complexity/exists-k-le-of-partrec.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, LIPIcs 187, paper 23, https://doi.org/10.4230/LIPIcs.STACS.2021.23 (Section 4: Definition 24, Theorem 26 and its proof with properties 1 and 2, Lemma 27, Lemma 28, Corollary 29 and footnote 6).
