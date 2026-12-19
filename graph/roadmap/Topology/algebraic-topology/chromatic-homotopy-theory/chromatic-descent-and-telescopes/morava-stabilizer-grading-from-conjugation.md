# The grading of the Morava stabilizer algebra from conjugation

**Proposition (Ravenel, 6.2.5).** Fix a prime $p$ and an integer $n\ge1$, and put $q=p^n$ and $K(n)_*=\mathbb{F}_p[v_n^{\pm1}]$. Let $\Sigma(n)=K(n)_*\otimes_{BP_*}BP_*BP\otimes_{BP_*}K(n)_*$ be the base change of the Brown–Peterson cooperation algebra along the coefficient map that kills $p$ and the $v_j$ for $j\ne n$ and sends $v_n$ to $v_n$. Setting $v_n=1$ gives

$$
S(n)=\mathbb{F}_p[t_1,t_2,\ldots]/(t_k^q-t_k:k>0),\qquad |t_k|=2(p^k-1)\pmod{2(q-1)}.
$$

Write $S(n)_j$ for the component of internal degree $j$ modulo $2(q-1)$ and set $t_0=1$. Let $F_n$ be the $p$-typical Honda formal group law over $\mathbb{F}_q$ with $p$-series $[p]_{F_n}(x)=x^{p^n}$. Let $E=\operatorname{End}_{\mathbb{F}_q}(F_n)$, let $\mathfrak a$ be its maximal ideal, and let $U_n$ be the units congruent to $1$ modulo $\mathfrak a$, with the topology of congruence modulo powers of $\mathfrak a$. Via profinite Hopf duality, $S(n)\otimes_{\mathbb{F}_p}\mathbb{F}_q$ is the algebra of continuous $\mathbb{F}_q$-valued functions on $U_n$, where $t_k(g)\in\mathbb{F}_q$ is the coordinate in the formal group sum $g(x)=\sum_{k\ge0}^{F_n}t_k(g)x^{p^k}$ and $t_0(g)=1$.

Choose a generator $\bar\omega\in\mathbb{F}_q^\times$, and let $\omega$ be the linear automorphism $x\mapsto\bar\omega x$ of $F_n$. Define $T$ on functions by $(Tf)(g)=f(\omega^{-1}g\omega)$ for $g\in U_n$. For each $i\in\mathbb{Z}/(q-1)$, the $\bar\omega^i$-eigenspace of $T$ is exactly

$$
S(n)_{2i}\otimes_{\mathbb{F}_p}\mathbb{F}_q.
$$

On the generators, conjugation multiplies $t_k$ by $\bar\omega^{p^k-1}$; multiplying coordinates adds the corresponding exponents modulo $q-1$.

## Depends on

- [Presentation of the graded Morava stabilizer algebra](morava-stabilizer-algebra-presentation.md)
- [Profinite duality for the strict Morava stabilizer](strict-morava-stabilizer-hopf-duality.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 6, Corollary 6.1.16, p. 194, and §6.2, Definition 6.2.2, Theorem 6.2.3 and Proposition 6.2.5 with their proofs, pp. 195–197.
