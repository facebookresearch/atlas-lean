# Profinite duality for the strict Morava stabilizer

**Theorem (Ravenel, 6.2.3).** Fix a prime $p$ and an integer $n\ge1$, and put $q=p^n$ and $K(n)_*=\mathbb{F}_p[v_n^{\pm1}]$. Let $\Sigma(n)=K(n)_*\otimes_{BP_*}BP_*BP\otimes_{BP_*}K(n)_*$ be the base change of the Brown–Peterson cooperation algebra along the coefficient map that kills $p$ and the $v_j$ for $j\ne n$ and sends $v_n$ to $v_n$. Setting $v_n=1$ and forgetting the internal grading gives the Hopf algebra

$$
S(n)=\mathbb{F}_p[t_1,t_2,\ldots]/(t_k^q-t_k:k>0),\qquad t_0=1.
$$

The $t_k$ for $k>0$ are the specialized cooperation generators. For $r\ge1$, let $S(n)_{\le r}$ be the finite Hopf subalgebra they generate for $1\le k\le r$. Their union is $S(n)$, whose topological linear dual is

$$
S(n)^\vee=\varprojlim_r\operatorname{Hom}_{\mathbb{F}_p}(S(n)_{\le r},\mathbb{F}_p),
$$

with the inverse limit topology. Let $F_n$ be the $p$-typical Honda formal group law over $\mathbb{F}_q$ with $p$-series $[p]_{F_n}(x)=x^{p^n}$. Put $E=\operatorname{End}_{\mathbb{F}_q}(F_n)$ and let $\mathfrak a$ be its maximal ideal. Let $U_n$ be the subgroup of $E^\times$ consisting of units congruent to $1$ modulo $\mathfrak a$, with the profinite topology given by congruence modulo powers of $\mathfrak a$. Then

$$
S(n)^\vee\otimes_{\mathbb{F}_p}\mathbb{F}_q\cong\mathbb{F}_q[[U_n]]
$$

as profinite Hopf algebras, where $\mathbb{F}_q[[U_n]]$ is the inverse limit of the group algebras of the finite congruence quotients of $U_n$. The pairing with $g\in U_n$ is $\langle t_k,g\rangle=t_k(g)$, where the coordinates $t_k(g)\in\mathbb{F}_q$ are specified by

$$
g(x)=\sum_{k\ge0}^{F_n}t_k(g)x^{p^k},\qquad t_0(g)=1.
$$

The superscript $F_n$ means that the terms are added using the formal group law. The group $U_n$ is the strict stabilizer, not the full unit group $E^\times$.

## Depends on

- [Morava stabilizer group](morava-stabilizer-group.md)
- [Presentation of the graded Morava stabilizer algebra](morava-stabilizer-algebra-presentation.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 6, Corollary 6.1.16, p. 194, and §6.2, Definition 6.2.2 and Theorem 6.2.3 with its proof, pp. 195–196.
