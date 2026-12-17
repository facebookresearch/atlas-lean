# Hitting-set generator security

Let $m\ge 1$ and $\ell\ge 0$ be integers, let $\mathcal C$ be a class of Boolean functions on $\{0,1\}^m$, and let $0<\varepsilon<1$. A map $H:\{0,1\}^{\ell}\to\{0,1\}^m$ is an $\varepsilon$-secure hitting-set generator for $\mathcal C$ if, for each $C\in\mathcal C$ with $\Pr[C(U)=1]\ge\varepsilon$ for uniform $U\in\{0,1\}^m$, there is a seed $z\in\{0,1\}^{\ell}$ such that $C(H(z))=1$. The seed length is $\ell$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, and Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS (2021), doi:10.4230/LIPIcs.STACS.2021.23, Section 2.5, Definition 12, p. 23:10.
