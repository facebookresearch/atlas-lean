# The right-angled Artin group A(P_4) embeds in G_{m,n}

Let $m,n\geq 2$ be integers. Let $P_4$ be the path with four vertices, and let its right-angled [Artin group](../../braid-and-artin/artin-groups/artin-group.md) be given by the [presentation](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)

$$
A(P_4)=\mathrm{Gp}\langle A,B,C,D\mid AB=BA,\ BC=CB,\ CD=DC\rangle.
$$

There exists an injective [homomorphism](../../../semigroups-and-monoids/group-homomorphism.md) $i$ from $A(P_4)$ into the [group](../../../group-basics/group.md) [$G_{m,n}$](groups-g-mn.md) given on generators by

$$
i(A)=yx^my^{-1},\qquad
i(B)=y^{2n},\qquad
i(C)=x^m,\qquad
i(D)=xy^{2n}x^{-1}.
$$

## Depends on

- [Group](../../../group-basics/group.md)
- [The groups G_{m,n}](groups-g-mn.md)
- [Artin group](../../braid-and-artin/artin-groups/artin-group.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

None.

## Expansion

- Define the group $\mathrm{B}(S_{n,m})=\mathrm{Gp}\langle d,c_0,\dots,c_{n-1}\mid [c_i^m,d]=1\ (0\le i\le n-1)\rangle$ (Foniqi–Gray–Nyberg-Brodda, arXiv:2305.15672v2, Section 3, before Lemma 3.5).
- Prove that the homomorphism $\sigma\colon\mathrm{B}(S_{n,m})\to G_{m,n}$ with $\sigma(d)=y^{2n}$ and $\sigma(c_i)=y^ixy^{-i}$ for $0\le i\le n-1$ is injective (Foniqi–Gray–Nyberg-Brodda, arXiv:2305.15672v2, Lemma 3.5).
- Prove that the homomorphism $j\colon A(P_4)\to\mathrm{B}(S_{n,m})$ with $j(A)=c_1^m$, $j(B)=d$, $j(C)=c_0^m$ and $j(D)=c_0dc_0^{-1}$ is injective (used without proof in Foniqi–Gray–Nyberg-Brodda, arXiv:2305.15672v2, proof of Lemma 3.6, citing Nyberg-Brodda, Propositions 3.3 and 3.5).

## Sources

- I. Foniqi, R. D. Gray and C.-F. Nyberg-Brodda, "Membership problems for positive one-relator groups and one-relation monoids", Canadian Journal of Mathematics 78 (2026), no. 3, 802–841, https://doi.org/10.4153/S0008414X24000798; arXiv:2305.15672v2, §3, Lemma 3.6 and its proof.
