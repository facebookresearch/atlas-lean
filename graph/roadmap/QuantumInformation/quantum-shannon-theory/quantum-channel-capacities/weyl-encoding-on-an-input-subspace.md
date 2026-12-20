# Holevo information of Weyl encodings on an input subspace

Let $\Phi:\mathcal L(A)\to\mathcal L(B)$ be a quantum channel between nonzero finite-dimensional complex Hilbert spaces. Let $P$ be an orthogonal projection of rank $m\ge 1$ on $A$, choose an orthonormal basis $e_1,\ldots,e_m$ of its range, and take $R$ to be a copy of $A$. Write $\tau=P/m$ and

$$
|\psi\rangle=\frac{1}{\sqrt m}\sum_{k=1}^m |e_k\rangle_A\otimes|e_k\rangle_R.
$$

On the range of $P$ let $Ue_k=e_{k+1}$ with $e_{m+1}=e_1$, and $Ve_k=\exp(2\pi i k/m)e_k$. Extend both by the identity on the orthogonal complement. For $a,b\in\{1,\ldots,m\}$ let

$$
|\psi_{ab}\rangle=(U^aV^b\otimes I_R)|\psi\rangle,\qquad
\sigma_{ab}=(\Phi\otimes\mathrm{id}_R)(|\psi_{ab}\rangle\langle\psi_{ab}|),
$$

where $I_R$ is the identity operator and $\mathrm{id}_R$ is the identity channel. With uniform probabilities $1/m^2$, the output ensemble has Holevo information

$$
\chi= S(\tau)+S(\Phi(\tau))-
S\bigl((\Phi\otimes\mathrm{id}_R)(|\psi\rangle\langle\psi|)\bigr),
$$

where $S$ is von Neumann entropy in bits.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Unitary evolution and elementary gates](../../quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Basic properties of von Neumann entropy](../classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- A. S. Holevo, *On entanglement-assisted classical capacity*, Journal of Mathematical Physics 43 (2002). [arXiv:quant-ph/0106075v2](https://arxiv.org/pdf/quant-ph/0106075v2), §II, p. 3, proof of (7), from the definition of the Weyl operators through the evaluation of both entropy terms.
