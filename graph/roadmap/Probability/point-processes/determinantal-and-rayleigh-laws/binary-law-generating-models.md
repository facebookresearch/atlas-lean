# Strongly Rayleigh generating polynomials and determinantal cylinder laws

**Strongly Rayleigh laws.** Specify the following generating-polynomial operations and law predicates. Subsets of a finite or countable set $E$ are identified with their Boolean characteristic functions and equipped with the product $\sigma$-algebra. Thus, for every $x\in E$, the membership event $\{S:x\in S\}$ is measurable.

For every finite $E$, the generating-polynomial operation assigns a complex multivariate polynomial $g_\mu$ to a measure $\mu$ on $2^E$. For probability measures it satisfies

$$
g_\mu(z)=\int z^S\,d\mu(S)=\sum_{S\subseteq E}\mu(\{S\})z^S,
\qquad z^S:=\prod_{i\in S}z_i.
$$

The map $\mu\mapsto g_\mu$ is injective on probability measures. Its image consists exactly of all multi-affine polynomials with nonnegative real coefficients such that $f(\mathbf 1)=1$, where $\mathbf 1$ is the all-ones vector. In particular, this is a one-to-one correspondence between probability measures on $2^E$ and that class of polynomials (§2.1, pp. 4–5).

A complex multivariate polynomial is stable if it is nonzero whenever every input coordinate has positive imaginary part. It is real stable if it is stable and all its coefficients are real (Definition 2.9, p. 9). For a measure $\mu$ on $2^E$ with finite $E$, the strongly Rayleigh predicate holds exactly when $\mu$ is a probability measure and $g_\mu$ is real stable (Definition 2.10, p. 9).

For countable $E$, the strongly Rayleigh predicate holds exactly when $\mu$ is a probability measure and, for every finite $A\subseteq E$, the projection of $\mu$ under $S\mapsto S\cap A$ is strongly Rayleigh (Definition 2.13, pp. 10–11).

**Determinantal laws.** Let $E$ be finite or countable and let $Q$ be a complex $E\times E$ kernel. A measure $\mu$ on $2^E$ is determinantal with kernel $Q$ exactly when it is a probability measure and, for every finite $A\subseteq E$,

$$
\mu(\{S:A\subseteq S\})=\det(Q\restriction A).
$$

Here $Q\restriction A$ is the matrix whose rows and columns are indexed by $A$, and the probability on the left is embedded into $\mathbb C$ (§1).

A bounded operator $Q$ on the complex Hilbert space $\ell^2(E)$ is a positive contraction exactly when it is self-adjoint and, for every $u\in\ell^2(E)$,

$$
0\le\operatorname{Re}\langle Qu,u\rangle
\le\operatorname{Re}\langle u,u\rangle.
$$

For self-adjoint $Q$, these are the real quadratic-form inequalities (§8).

**Invariance and factors of IID.** Let $\Gamma$ be a countable group acting on a finite or countable set $E$. A complex kernel $K$ is $\Gamma$-invariant exactly when

$$
K(\gamma x,\gamma y)=K(x,y)
$$

for every $\gamma\in\Gamma$ and every $x,y\in E$ (ICM 2014, §5, p. 157).

For actions of $\Gamma$ on measurable spaces $X$ and $Y$, a map $\phi:X\to Y$ is $\Gamma$-equivariant if

$$
\phi(\gamma x)=\gamma\phi(x)
$$

for every $\gamma\in\Gamma$ and every $x\in X$. An equivariant map is a $\Gamma$-factor exactly when it is measurable. For measures $\mu$ on $X$ and $\nu$ on $Y$, $\nu$ is a $\Gamma$-factor of $\mu$ exactly when there is such a factor $\phi$ with $\nu=\phi_*\mu$. A measure $\mu$ on $X$ is $\Gamma$-invariant exactly when $\mu(\gamma B)=\mu(B)$ for every measurable $B\subseteq X$ and every $\gamma\in\Gamma$ (Factors of IID on trees, §1).

On this page $\Gamma$ acts on $E=\Gamma$ by left multiplication. The induced action on configurations is $(\gamma\omega)(x)=\omega(\gamma^{-1}x)$. A measure $\mu$ on $2^\Gamma$ is a factor of IID exactly when there exists a measurable map $\phi:[0,1]^\Gamma\to2^\Gamma$ such that

$$
\phi(\gamma\omega)=\gamma\phi(\omega)
$$

for every $\gamma\in\Gamma$ and every $\omega\in[0,1]^\Gamma$, and $\mu=\phi_*\lambda^\Gamma$, where $\lambda^\Gamma$ is the product of Lebesgue probability measures on $[0,1]$.

## Remarks

**The source's claims beyond the statement above.**

R. Lyons, "Determinantal probability: basic properties and conjectures", ICM 2014, §5, p. 157: if a group $\Gamma$ acts on $E$ and $K$ is $\Gamma$-invariant, that is, $K(\gamma x, \gamma y) = K(x, y)$ for all $\gamma \in \Gamma$, $x \in E$ and $y \in E$ (equivalently, the operator $K$ is $\Gamma$-equivariant), then $\mathbf{P}^K$ is a $\Gamma$-invariant probability measure.

R. Lyons, "Determinantal probability measures", §1: conversely, a known fact (see, e.g., Section 8) is that whenever $Q$ represents, on $\ell^2(E)$, a positive contraction, some determinantal probability measure corresponds to $Q$.

J. Borcea, P. Brändén and T. M. Liggett, arXiv:0707.2340v2, Proposition 3.5, p. 18: a determinantal measure $\mu$ on $2^{[n]}$ with a positive-contraction matrix is strongly Rayleigh.

## Sources

- J. Borcea, P. Brändén and T. M. Liggett, "Negative dependence and the geometry of polynomials", *J. Amer. Math. Soc.* 22 (2009), 521–567, <https://doi.org/10.1090/S0894-0347-08-00618-8>; arXiv:0707.2340v2: §2.1 (pp. 4–5), Definitions 2.9 and 2.10 (p. 9), Definition 2.13 (pp. 10–11), Proposition 3.5 (p. 18).
- R. Lyons, "Determinantal probability measures", *Publ. Math. Inst. Hautes Études Sci.* 98 (2003), 167–212, <https://doi.org/10.1007/s10240-003-0016-0>; arXiv:math/0204325v4: §1 and §8.
- R. Lyons, "Determinantal probability: basic properties and conjectures", Proceedings of the International Congress of Mathematicians, Seoul, 2014: §5, p. 157; arXiv:1406.2707.
- R. Lyons, "Factors of IID on trees", *Combin. Probab. Comput.* 26 (2017), 285–300, <https://doi.org/10.1017/S096354831600033X>: §1.
