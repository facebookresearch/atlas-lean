# The right-angled Artin group of a four-vertex path embeds in the four-strand braid group

Let $P_4$ be the path with vertices $a,b,c,d$ in that order. Its right-angled Artin group is

$$
A(P_4)=\langle a,b,c,d\mid ab=ba,\ bc=cb,\ cd=dc\rangle.
$$

Let $\sigma_1,\sigma_2,\sigma_3$ be the standard generators of the braid group $B_4$ on four strands.

**Theorem (Droms, Lewin and Servatius).** The following assignments extend to an injective group homomorphism $A(P_4)\to B_4$:

$$
a\mapsto \sigma_2^2,\qquad
b\mapsto (\sigma_2\sigma_3\sigma_2)^2,\qquad
c\mapsto \sigma_3^2,\qquad
d\mapsto \sigma_1^2.
$$

## Depends on

- [Artin group](artin-group.md)
- [Generators of the Artin group](of.md)
- [Braid group on $n$ strands](../endomorphisms-of-braid-groups/braid-group.md)
- [Group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [Braid relations in the Artin group](braid-relation.md)
- [Universal property of presented groups](../../finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)

## Expansion

The missing results are a normal form for $A(P_4)$ and nontriviality in $B_4$ of the images of nonempty reduced normal forms.

## Sources

- R. D. Gray and C.-F. Nyberg-Brodda, "Membership problems in braid groups and Artin groups", *Journal of the London Mathematical Society* 112(4), 2025, article e70326, doi:10.1112/jlms.70326; read as arXiv:2409.11335v3, <https://arxiv.org/abs/2409.11335v3>: Theorem 3.3 (Droms, Lewin and Servatius), with the numbering of that version.
