# Casselman's square-integrability criterion

Let $G=\mathbf G(F)$, where $\mathbf G$ is a connected reductive group over a non-archimedean local field $F$, and let $Z_G$ be its centre. Fix a [minimal parabolic subgroup](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md) $P_\emptyset$, with simple roots $\Delta$. For each $\Theta\subseteq\Delta$, write $P_\Theta=M_\Theta N_\Theta$. Let $A_\emptyset$ be the maximal split torus of the Levi [subgroup](../../../GroupTheory/group-basics/subgroup.md) of $P_\emptyset$ and $A_\emptyset(\mathcal O)$ its maximal [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) subgroup. Let $A_\Theta$ be the split centre of $M_\Theta$, $A_\Theta^{-}=\{a\in A_\Theta:|\alpha(a)|\le1$ for every $\alpha\in\Delta\setminus\Theta\}$, $A_\Delta$ the split centre of $G$, and $\delta_\emptyset(p)=|\det\operatorname{Ad}(p)|_{\mathfrak n_\emptyset}|$ the modulus character of $P_\emptyset$, where $\mathfrak n_\emptyset$ is the [Lie algebra](../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md) of its unipotent radical.

Let $\omega$ be a character of $Z_G$ and let $(\pi,V)$ be an [admissible representation](smooth-representations-of-p-adic-groups.md) on which $Z_G$ acts through $\omega$. Then $(\pi,V)$ is square-integrable modulo $Z_G$ if and only if $\omega$ is unitary and, for every $\Theta\subseteq\Delta$ and every central exponent $\chi$ of $\pi$ with respect to $P_\Theta$, in the [Jacquet-module notation](parabolic-induction-and-jacquet-functors.md),

$$
\bigl|\chi(a)\delta_\emptyset(a)^{-1/2}\bigr|<1
\qquad
\text{for every }a\in
A_\Theta^{-}\setminus A_\emptyset(\mathcal O)A_\Delta.
$$

## Depends on

- [Smooth and admissible representations of p-adic groups](smooth-representations-of-p-adic-groups.md)
- [Parabolic induction and Jacquet functors](parabolic-induction-and-jacquet-functors.md)
- [Parabolic subgroups, Bruhat–Tits buildings and Moy–Prasad filtrations](parabolic-subgroups-buildings-and-moy-prasad-filtrations.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Lie algebra](../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Proof depends on

- [Uniform chamberwise Jacquet identity](uniform-chamberwise-jacquet-identity.md)
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](cartan-decomposition-and-satake-isomorphism.md)

## Expansion

- Define square-integrability modulo $Z_G$: $\omega$ is unitary and $|\langle\pi(g)v,\widetilde v\rangle|^2$ is integrable on $G/Z_G$ for all $v\in V$ and $\widetilde v\in\widetilde V$ (Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, §2.5).
- Define the central exponents of $\pi$ with respect to $P_\Theta$: the characters $\chi$ of $A_\Theta$ that occur as generalized eigencharacters of $A_\Theta$ on $V_{N_\Theta}$ (Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, §4.4).
- Prove, from the [Cartan decomposition](cartan-decomposition-and-satake-isomorphism.md), that $G=\bigcup_{t\in T}\widetilde K\,tA_\emptyset^{-}\widetilde K$ for a finite subset $T$ of $M(F)$ containing $1$, where $\widetilde K$ is a special maximal compact subgroup fixing a special vertex in the apartment of $A_\emptyset$ (not covered in Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, §4.4).
- Prove that an $A_\Theta$-finite function on $A_\Theta^{-}$ is a finite sum of products of characters of $A_\Theta$ with polynomial functions, and that such a sum is square-summable on $A_\Theta^{-}$ modulo $A_\Delta$ exactly when every character occurring has absolute value less than $1$ on $A_\Theta^{-}\setminus A_\emptyset(\mathcal O)A_\Delta$ (stated without proof in Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, §4.4, 4.4.1–4.4.3).
- Prove that $|\langle\pi(g)v,\widetilde v\rangle|^2$ is integrable on $\widetilde KA_\emptyset^{-}\widetilde K/A_\Delta$ for all $v\in V$ and $\widetilde v\in\widetilde V$ exactly when $|\chi(a)\delta_\emptyset(a)^{-1/2}|<1$ for every central exponent $\chi$ of $\pi$ with respect to every $P_\Theta$ and every $a\in A_\Theta^{-}\setminus A_\emptyset(\mathcal O)A_\Delta$ (Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, Corollary 4.4.5 and Proposition 1.5.2).
- Prove the same equivalence on $\widetilde K\,tA_\emptyset^{-}\widetilde K/A_\Delta$ for every $t\in T$ with $t\ne1$ (not covered in Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups*, §4.4).

## Sources

- W. Casselman, [*Introduction to the theory of admissible representations of p-adic reductive groups*](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf), draft dated 1 May 1995: §4.4, Theorem 4.4.6.
