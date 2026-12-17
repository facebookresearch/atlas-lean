# Evaluation of the spherical Rankin–Selberg integral

Let $F$ be a non-archimedean local field of characteristic zero, with ring of integers $\mathcal O$, uniformizer $\varpi$, residue cardinality $q=|\mathcal O/\varpi\mathcal O|$, and absolute value $|\varpi|=q^{-1}$. Let $1\le m\le n$ be integers. For a positive integer $r$ write $G_r=\mathrm{GL}_r(F)$, $K_r=\mathrm{GL}_r(\mathcal O)$, and let $N_r$ be the upper unitriangular subgroup of $G_r$. Normalize the Haar measures so that $K_r$ and $N_r\cap K_r$ each have volume one in their respective groups, and use the resulting quotient measures. Let $\pi$ and $\pi'$ be irreducible admissible smooth unitary generic representations of $G_n$ and $G_m$ with nonzero $K_n$- and $K_m$-fixed vectors, respectively. Take a continuous additive character $\psi$ of $F$ trivial on $\mathcal O$ but not on $\varpi^{-1}\mathcal O$. Let $W$ and $W'$ be the right $K_n$- and $K_m$-invariant Whittaker functions in the respective models for the characters $u\mapsto\psi(\sum_{i=1}^{n-1}u_{i,i+1})$ and $u\mapsto\psi(\sum_{i=1}^{m-1}u_{i,i+1})^{-1}$, normalized by $W(1)=W'(1)=1$. Write $A_\pi$ and $A_{\pi'}$ for the Satake matrices: for a spherical representation of $G_r$, the eigenvalues of its Satake matrix are $\mu_i(\varpi)$, $1\le i\le r$, where the representation is the spherical constituent of normalized induction from the upper triangular subgroup of the diagonal characters $\mu_i$ trivial on $\mathcal O^\times$. Normalized induction includes the square root of the upper triangular subgroup's modulus character.

In the half-plane of absolute convergence, put

$$
Z(s)=\begin{cases}
\displaystyle\int_{N_m\backslash G_m} W(\operatorname{diag}(h,I_{n-m}))W'(h)|\det h|^{s-(n-m)/2}\,dh, & m<n,\\[6pt]
\displaystyle\int_{N_n\backslash G_n} W(h)W'(h)1_{\mathcal O^n}(e_nh)|\det h|^s\,dh, & m=n,
\end{cases}
$$

where $I_j$ denotes the identity matrix of size $j$, $e_n=(0,\ldots,0,1)$ is a row vector, and $1_{\mathcal O^n}$ is the indicator of the lattice $\mathcal O^n$. For $\operatorname{Re}s$ sufficiently large the integral equals

$$
Z(s)=\det(I_{nm}-q^{-s}A_\pi\otimes A_{\pi'})^{-1}.
$$

## Depends on

None.

## Proof depends on

- [Shintani's formula for spherical Whittaker functions of GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/shintani-formula-for-spherical-whittaker-functions.md)

## Sources

- J. W. Cogdell, "Lectures on L-functions, converse theorems, and functoriality for GL_n", in Lectures on Automorphic L-functions, Fields Institute Monographs 20, American Mathematical Society (2004), author's version https://people.math.osu.edu/cogdell.1/fields-www.pdf, Lecture 7, Proposition 7.5 and the equal-rank paragraph following Theorem 7.1, p. 58.
