# Color factors for quark–antiquark exchange

**Theorem.** For the fundamental and antifundamental representations of $SU(3)$, take Hermitian generators $T^a=\lambda^a/2$ on the quark and $-\overline{T^a}$ on the antiquark, where the bar denotes entrywise conjugation. The exchange color factor on either channel $R$ of $\mathbf 3\otimes\bar{\mathbf 3}=\mathbf 1\oplus\mathbf 8$ is

$$
\kappa_R=\tfrac12\big(C(R)-C(\mathbf 3)-C(\bar{\mathbf 3})\big),
\qquad \kappa_{\mathbf 1}=-\tfrac43,\qquad \kappa_{\mathbf 8}=\tfrac16.
$$

Here $C(R)$ is the quadratic Casimir in the same normalization. The two scalars are the eigenvalues of the tensor-product color operator $K=\sum_{a=1}^8 T^a\otimes(-\overline{T^a})$ on the singlet and octet, of dimensions one and eight respectively.

## Expansion

Squaring the total generators on $\mathbf 3\otimes\bar{\mathbf 3}$ gives the two one-particle Casimirs plus $2K$. On a channel $R$ their total square is $C(R)$. Insert $C(\mathbf 1)=0$, $C(\mathbf 8)=3$ and $C(\mathbf 3)=C(\bar{\mathbf 3})=4/3$ to get the two numbers in the theorem.

To translate the channel factors into a matrix calculation, send $e_i\otimes\bar e_j$ to $E_{ij}$. A tensor action $A\otimes B$ then sends $X$ to $AXB^{\mathsf T}$. For $B=-\overline{T^a}$, Hermiticity gives $B^{\mathsf T}=-T^a$. Splitting $X$ with the two projections derived on the [color components page](color-channel-projections.md) gives the matrix identity

$$
-\sum_{a=1}^8 T^aXT^a=-\tfrac43 P_1(X)+\tfrac16 P_8(X)
=\tfrac16X-\tfrac12(\operatorname{tr}X)I_3.
$$

For $X=I_3$ this reproduces the negative of the [fundamental Casimir](color-casimir-fundamental.md). On $E_{12}$ the output is $E_{12}/6$, whereas on $E_{11}$ it is $E_{11}/6-I_3/2$: a diagonal matrix unit need not be a pure singlet. As a separate check, $\operatorname{tr}K=-\sum_a |\operatorname{tr}T^a|^2=0$, consistent with $-4/3+8/6=0$.

## What the sign predicts

For a static heavy quark–antiquark pair at short separation $r>0$ in natural units, the tree-level Coulomb potential in a channel with eigenvalue $\kappa$ is $\kappa\,\alpha_s/r$, where $\alpha_s=g_s^2/(4\pi)$. Thus the singlet potential is attractive and the octet potential repulsive. The color algebra is exact; interpreting it as a potential uses leading-order perturbation theory, not a derivation of confinement or of the spectrum.

## Depends on

- [Quadratic Casimir of the quark color representation](color-casimir-fundamental.md)
- [Singlet and octet color components of a quark–antiquark pair](color-channel-projections.md)

## Proof depends on

- [Quadratic Casimir of the quark color representation](color-casimir-fundamental.md)
- [Singlet and octet color components of a quark–antiquark pair](color-channel-projections.md)

## Sources

- D. Tong, [*The Standard Model*](https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf), §3.1.4: Eq. (3.25) gives the channels; Eqs. (3.27)–(3.31) derive the Casimir difference and give the Casimirs; Eqs. (3.32)–(3.33) give the singlet and adjoint factors for $SU(N)$, specialized here to $N=3$.
- N. Brambilla, A. Pineda, J. Soto and A. Vairo, [*Effective-field theories for heavy quarkonium*](https://arxiv.org/pdf/hep-ph/0410047v2), Eqs. (115) and (122) in the open version ([published review](https://doi.org/10.1103/RevModPhys.77.1423)), for the leading static potentials, not the matrix identity in the expansion.
