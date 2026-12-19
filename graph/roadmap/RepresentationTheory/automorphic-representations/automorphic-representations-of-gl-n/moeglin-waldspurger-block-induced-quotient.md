# The induced quotient of a Mœglin–Waldspurger block

**Theorem.** Let $F$ be a number field with adele ring $\mathbb A_F$, let $m,n$ be positive integers, and let $\mu$ be an irreducible unitary cuspidal automorphic representation of $\mathrm{GL}_m(\mathbb A_F)$. Let $P$ be the standard block upper-triangular parabolic of $\mathrm{GL}_{mn}$ with $n$ diagonal blocks of size $m$. For $1\leq j\leq n$, put $s_j=(n+1-2j)/2$ and $\rho_j=\mu|\det|^{s_j}$, where $|\det|$ is the determinant followed by the idelic norm.

Inflate $\rho_1\otimes\cdots\otimes\rho_n$ from the Levi quotient $\mathrm{GL}_m(\mathbb A_F)^n$ to $P(\mathbb A_F)$. Its normalized parabolic induction to $\mathrm{GL}_{mn}(\mathbb A_F)$ has a unique irreducible quotient $\pi$. This quotient is unitary, and its restriction to $\mathrm{GL}_{mn}(\mathbb A_F)^1:=\ker|\det|$ occurs as an irreducible subrepresentation of $L^2_{\mathrm{disc}}(\mathrm{GL}_{mn}(F)\backslash\mathrm{GL}_{mn}(\mathbb A_F)^1)$, the discrete part of the square-integrable spectrum on that quotient.

Moreover, $\pi\simeq\rho_1\boxplus\cdots\boxplus\rho_n$, where $\rho_1\boxplus\cdots\boxplus\rho_n$ denotes the isobaric sum defined as follows: at each place $v$ of $F$, its local component is the Langlands quotient of the normalized parabolic induction from $P(F_v)$ to $\mathrm{GL}_{mn}(F_v)$ of the tensor product $\rho_{1,v}\otimes\cdots\otimes\rho_{n,v}$ on the Levi, inflated to $P(F_v)$. Here $F_v$ is the completion of $F$ at $v$ and $\rho_{j,v}$ is the local component of $\rho_j$.

## Depends on

- [Jacquet–Shalika classification of automorphic representations of GLₙ](jacquet-shalika-classification.md), for isobaric sums

## Sources

- J. Arthur, “An introduction to the trace formula,” in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, American Mathematical Society, 2005, 1–263, <https://www.claymath.org/library/proceedings/cmip04c.pdf>: §26, Theorem 26.2, p. 191, for the equal-block parabolic, the inducing data, and the unique irreducible quotient occurring discretely.
- T. Kaletha, A. Mínguez, S. W. Shin and P.-J. White, “Endoscopic classification of representations: inner forms of unitary groups,” <https://arxiv.org/pdf/1409.3731>: §1.3.2, p. 64, for the definition of $\mathcal A_2(N)$ as the unitary part of $\mathcal A_2^+(N)$, the place-by-place definition of the isobaric sum in (1.3.1), and the description of the discrete-spectrum representation by the ordered cuspidal twists in (1.3.2).
