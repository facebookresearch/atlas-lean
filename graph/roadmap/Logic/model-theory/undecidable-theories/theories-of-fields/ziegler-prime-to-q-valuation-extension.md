# A valuation extension of index prime to $q$

Let $H_1$ be a field with a discrete valuation $v_1$, let $H_2/H_1$ be a finite field extension, and let $q$ be a prime such that $q\nmid[H_2:H_1]$. Here valuations are written additively: a valuation $v$ on a field $H$ maps $H^\times=H\setminus\{0\}$ onto an ordered abelian group $vH$, sends $0$ to $\infty$, and satisfies $v(xy)=v(x)+v(y)$ and $v(x+y)\ge\min(v(x),v(y))$. It is discrete if $vH$ is order-isomorphic to $\mathbb Z$ as a group. Its valuation ring is $\mathcal O_v=\{x\in H:v(x)\ge0\}$.

There exists a valuation $v_2$ on $H_2$ extending $v_1$ such that $q\nmid[v_2H_2:v_1H_1]$. Extending means $\mathcal O_{v_2}\cap H_1=\mathcal O_{v_1}$; the index is taken after identifying $v_1H_1$ with the subgroup of $v_2H_2$ given by restriction to $H_1^\times$. The field extension need not be separable.

## Proof depends on

- The fundamental equality for a discrete valuation in a finite separable extension expresses the extension degree as the sum, over the prolongations, of their value-group indices times their residue-field degrees. If every index were divisible by $q$, so would be the degree.
- The factorization of a finite extension into a separable step followed by a purely inseparable step. A nontrivial purely inseparable step has degree a power of the positive field characteristic, a unique prolongation, and value-group index a power of that same characteristic. Since $q$ does not divide the total degree, this step cannot make the index divisible by $q$.

## Sources

- B. Tyrrell, “Finite undecidability in NIP fields,” *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; [arXiv:2210.12729v4](https://arxiv.org/pdf/2210.12729v4), §3, Lemma 3.2, p. 4 of the arXiv version, citing Ziegler (1982), Lemma 1.
