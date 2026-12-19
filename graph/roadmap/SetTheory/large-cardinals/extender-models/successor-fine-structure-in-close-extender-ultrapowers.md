# First projectum, standard parameter, and core in close extender ultrapowers

For a premouse $P$, let $C_0(P)$ be its $\Sigma_0$ code in the sense of Steel’s Definition 2.11. Membership in a coded structure means membership in its universe. Let $\rho_0(P)$ be the ordinal height of $C_0(P)$; every premouse is $0$-sound.

- The **first projectum** $\rho_1(P)$ is the least ordinal $\alpha$ with a subset that is $\Sigma_1$-definable over $C_0(P)$ from parameters but does not belong to $C_0(P)$.
- The **first standard parameter** $p_1(P)$ is the lexicographically least finite strictly decreasing sequence of ordinals $p$ (possibly empty) such that some set $A$ is $\Sigma_1$-definable over $C_0(P)$ from the single parameter $p$ and $A\cap\rho_1(P)$ does not belong to $C_0(P)$.
- The **first core** $C_1(P)$ is the transitive collapse of the substructure of $C_0(P)$ consisting of elements whose singletons are $\Sigma_1$-definable over $C_0(P)$ from parameters in $\rho_1(P)\cup\{p_1(P)\}$.
- The premouse $P$ is **$1$-solid** if every subset of $\rho_1(P)$ in $C_0(P)$ is in $C_1(P)$ and the following holds: writing $p_1(P)=\langle\alpha_i:i<\ell\rangle$ with $\ell<\omega$, for each $i<\ell$, every set $A$ that is $\Sigma_1$-definable over $C_0(P)$ using only preceding entries as parameters satisfies $A\cap\alpha_i\in C_0(P)$. The premouse $P$ is **$1$-sound** if it is $1$-solid and $C_1(P)=C_0(P)$.

**Lemma (Steel, Lemma 2.23, degree-zero case of the successor-degree clause).** Let $M$ be a $1$-solid premouse and let $E$ be a $(\kappa,\lambda)$-extender over $C_0(M)$ with critical point $\kappa$. Assume $E$ is close to $C_0(M)$: for each finite $a\subseteq\lambda$, the component $E_a$ is $\Sigma_1$-definable over $C_0(M)$ from parameters, and $E_a\cap A\in C_0(M)$ whenever $A\in C_0(M)$ has size at most $\kappa$ in $C_0(M)$.

Suppose $\rho_1(M)\le\kappa<\rho_0(M)$ and the ordinary extender ultrapower $\operatorname{Ult}(C_0(M),E)$ is the code $C_0(N)$ of a premouse $N$. This is the ultrapower using functions belonging to $C_0(M)$, which Steel also denotes by $\operatorname{Ult}_0(C_0(M),E)$. Let $\pi:C_0(M)\to C_0(N)$ be its canonical embedding. Then

$$
\rho_1(N)=\rho_1(M),\qquad p_1(N)=\pi(p_1(M)),\qquad C_1(N)=C_1(M).
$$

In particular, $N$ is $0$-sound but not $1$-sound.

## Depends on

- [Fine extender sequences and premice](fine-extender-sequences-and-premice.md)
- [Extenders and their ultrapowers](extender-over-a-transitive-model.md)

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, October 26, 2006 preprint](https://math.berkeley.edu/~steel/papers/steel1.pdf): §2.3, Definition 2.11 (p. 15) and Definitions 2.12–2.16 (pp. 16–17); §2.4, ordinary extender ultrapowers and the degree-zero convention (pp. 18–19), Definition 2.22 and the degree-zero instance of the successor-degree clause of Lemma 2.23 (p. 20).
