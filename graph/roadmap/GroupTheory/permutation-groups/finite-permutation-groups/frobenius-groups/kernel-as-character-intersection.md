# The Frobenius kernel as an intersection of character kernels

Let $G$ be a finite Frobenius permutation group, let $H$ be a point stabilizer, and let $K$ consist of the identity and the elements fixing no point. For each nontrivial irreducible complex character $\varphi$ of $H$, put

$$
\varphi^*=\operatorname{Ind}_H^G(\varphi-\varphi(1)1_H)+\varphi(1)1_G,
$$

where $1_H$ and $1_G$ are the trivial characters. Then

$$
K=\bigcap_{\varphi\in\operatorname{Irr}(H),\ \varphi\ne 1_H}\ker(\varphi^*).
$$

Here $\operatorname{Irr}(H)$ denotes the irreducible complex characters of $H$, and the kernel of a character is the kernel of a representation affording it.

## Depends on

- [Frobenius permutation action](frobenius-permutation-action.md)
- [Stabilizer of a point under a group action](../../group-actions/stabilizer-group-action.md)
- [Extending irreducible characters of a Frobenius complement](extending-complement-characters.md)
- [Character of an isomorphism class](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun.md)
- [Induced class function](../../../characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-class-function.md)
- [Character of the trivial representation](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun-triv.md)
- [Kernel of a homomorphism from a group](../../../group-basics/group-homomorphism-kernel.md)

## Proof depends on

- [Stabilizers of points in one orbit are conjugate](../../group-actions/stabilizers-in-one-orbit-are-conjugate.md)
- [Normal subgroups disjoint from a Frobenius complement](normal-subgroups-disjoint-from-complement.md)
- [The kernel of a homomorphism from a group is a normal subgroup](../../../group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md)
- [Column orthogonality at the identity](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/regular-character-vanishes.md)
- [The character-kernel criterion](../../../characters-of-finite-groups/irreducible-characters-and-class-functions/character-kernel-criterion.md)
- [The intersection of irreducible character kernels](../../../characters-of-finite-groups/irreducible-characters-and-class-functions/intersection-of-irreducible-character-kernels.md)

## Sources

- P. Perumal, [*On the Theory of the Frobenius Groups*](https://hdl.handle.net/10413/8853), MSc thesis, University of KwaZulu-Natal, 2012, §2.2, proof of Theorem 2.2.5, especially the intersection and its identification on p. 27; the characters are constructed on pp. 25–27. For the kernel convention see Definition 1.3.13, p. 12; for the intersection of all irreducible character kernels see Corollary 1.3.23, p. 18.
- P. Perumal, [*On the Theory of the Frobenius Groups*](https://researchspace.ukzn.ac.za/items/4f38eca5-8b0e-49cd-a269-0deeab7ac215), MSc thesis, University of KwaZulu-Natal, 2012, §2.2, proof of Theorem 2.2.5, p. 27 (Perumal writes $N$ for the Frobenius kernel and $K$ for the intersection), with Definition 1.3.13, p. 12, and Corollary 1.3.23, p. 18.
