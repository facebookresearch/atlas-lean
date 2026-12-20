# Cuspidal support variety of an inertial class

Let $G$ be the group of points of a connected reductive group over a non-archimedean local field
$F$. Fix an $F$-Levi subgroup with group of points $M$ and an irreducible smooth supercuspidal
complex representation $\sigma$ of $M$. Write $\mathfrak s=[M,\sigma]_G$ for the class of this
pair under conjugation by $G$ and twisting by unramified characters of the Levi subgroup.

Let $\Psi(M)$ be the unramified character torus of $M$. Write $\Theta_{\mathfrak s}$ for the
set of isomorphism classes of the twists $\sigma\otimes\chi$ with $\chi\in\Psi(M)$. The finite
group of unramified self-twists is

$$
X_\sigma=\{\eta\in\Psi(M):\sigma\otimes\eta\cong\sigma\}.
$$

Give $\Theta_{\mathfrak s}$ the variety structure transported by the bijection

$$
\Psi(M)/X_\sigma \longrightarrow \Theta_{\mathfrak s},\qquad
\chi X_\sigma\longmapsto [\sigma\otimes\chi].
$$

The normalizer $N_G(M)$ acts on isomorphism classes of representations $\tau$ of $M$ by
${}^n\tau(m)=\tau(n^{-1}mn)$ for $n\in N_G(M)$ and $m\in M$. Use the stabilizer
of the **set** of twists in $N_G(M)/M$:

$$
W_{\mathfrak s}=\{nM\in N_G(M)/M:[{}^n\sigma]\in\Theta_{\mathfrak s}\}.
$$

The **cuspidal support variety** for $\mathfrak s$ is the affine quotient

$$
\Omega_{\mathfrak s}=\Theta_{\mathfrak s}/W_{\mathfrak s},\qquad
\mathbb C[\Omega_{\mathfrak s}]=\mathbb C[\Theta_{\mathfrak s}]^{W_{\mathfrak s}}.
$$

The superscript denotes the regular functions invariant under the indicated action on twists.

## Depends on

- [Unramified character torus of a Levi subgroup](unramified-character-torus.md)
- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for twisting by a character
- [Cuspidal representations and Jacquet's embedding theorem](../representations-of-p-adic-reductive-groups/cuspidal-representations-and-jacquet-embedding.md)
- [Uniqueness of cuspidal support](../representations-of-p-adic-reductive-groups/uniqueness-of-cuspidal-support.md), for cuspidal supports up to conjugacy

## Proof depends on

None.

## Sources

- M. Solleveld, *Endomorphism algebras and Hecke algebras for reductive p-adic groups*, Journal of Algebra 606 (2022), 371–470, [arXiv:2005.07899v3](https://arxiv.org/abs/2005.07899v3), Introduction, pp. 3–4 (self-twists and the quotient by the stabilizer), §1, pp. 9–10 (the orbit $\mathcal O$, its variety structure and the action of $W(M,\mathcal O)$), and §5.2, (5.30), p. 34 (invariant functions).
