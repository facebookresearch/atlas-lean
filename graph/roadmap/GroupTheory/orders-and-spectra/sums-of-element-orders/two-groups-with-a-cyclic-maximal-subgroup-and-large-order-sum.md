# Finite 2-groups with a cyclic maximal subgroup and a large square-normalized order sum

Let $G$ be a finite $2$-group with a cyclic maximal subgroup.

1. If $\sigma(G) > 7/16$, then $G$ is cyclic.
2. If $\sigma(G) > 27/64$, then $G$ is cyclic or $G \cong C_2 \times C_2$.
3. If $\sigma(G) > 13/36$, then $G$ is cyclic, $G \cong C_2 \times C_2$ or $G \cong Q_8$.

## Depends on

- [Normalization by the square of the group order](square-normalized-sum.md)

## Proof depends on

- [Cyclic prime-power formula](cyclic-prime-power-formula.md)

See Expansion for the classification prerequisite.

## Expansion

The remaining prerequisite is Suzuki's classification (Group Theory II, Chapter 4, Theorem 4.1, cited by Tărnăuceanu). Its noncyclic cases are listed below, with the small-rank restrictions. Here $G$ has order $2^n$, and $\langle x\rangle$ is the cyclic subgroup of order $2^{n-1}$. Its contribution to $\psi(G)$ is $(2^{2n-1}+1)/3$.

- For $C_2\times C_{2^{n-1}}$ ($n\ge2$), the other coset has the corresponding orders of $x^i$, except the identity's order $1$ is replaced by $2$. The result is $\sigma=1/3+5/(3\cdot4^n)$.
- For the modular group $M(2^n)$ ($n\ge4$), $(x^iy)^2=x^{(2+2^{n-2})i}$. The multiplier is twice an odd integer, so for $x^i\ne1$ the square has half the order of $x^i$. The coset orders are the same as in the direct product case. In particular $\sigma(M(16))=87/256<13/36$. The printed value $2^{-n}$ is incorrect.
- In the dihedral case ($n\ge3$), every outside element has order $2$, so $\sigma=1/6+2^{-n}+1/(3\cdot4^n)$.
- In the generalized quaternion case ($n\ge3$), use the usual presentation with $y^2=x^{2^{n-2}}$ and $yxy^{-1}=x^{-1}$. Every outside element has order $4$, so $\sigma=1/6+2^{1-n}+1/(3\cdot4^n)$.
- In the semidihedral case ($n\ge4$), $(x^iy)^2=x^{2^{n-2}i}$, making half the coset have order $2$ and half order $4$. Thus $\sigma=1/6+3\cdot2^{-n-1}+1/(3\cdot4^n)$.

Each expression decreases with $n$ in its stated range. Above $13/36$, the only noncyclic cases are $C_2\times C_2$ with $7/16$ and $Q_8$ with $27/64$. The two higher strict thresholds then give (1) and (2). A full expansion should link the classification and the cyclic order-sum formula used in these counts.

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340v1), read in version 1, whose numbering is used (the source writes $\psi''$ for $\sigma$): Lemma 2.2 and its proof.
