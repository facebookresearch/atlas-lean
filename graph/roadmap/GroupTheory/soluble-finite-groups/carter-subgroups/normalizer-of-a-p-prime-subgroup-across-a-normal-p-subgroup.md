# The normalizer of a subgroup of order prime to p across a normal p-subgroup

Let $p$ be a prime and $f:K\to B$ a surjective homomorphism of finite groups with $|\ker f|=p^a$, $a\ge0$, and $B$ [nilpotent](../../commutators-and-engel-conditions/nilpotent-group.md). Write $|B|=p^bm$ with $p\nmid m$, and let $H$ be a subgroup of $K$ of order $m$. Then:

1. $f(N_K(H))=B$.
2. $N_K(H)=H\times S$ for every Sylow $p$-subgroup $S$ of $N_K(H)$: the elements of $S$ commute with those of $H$, and $H\cap S=1$.
3. $N_K(H)$ is nilpotent, and $H$ is the set of the elements of $N_K(H)$ whose orders are not divisible by $p$.

## Depends on

- [Normalizer](../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)
- [Nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md)
- [Kernel of a group homomorphism](../../group-basics/group-homomorphism-kernel.md)

## Proof depends on

- [Normalizer indices for lifts of coprime characteristic subgroups](normalizer-indices-for-coprime-lifts.md), for item 1
- [Characterizations of finite nilpotent groups](../../commutators-and-engel-conditions/criteria-for-nilpotency/finite-nilpotent-groups/characterizations-of-finite-nilpotent-groups.md)
- [Schur–Zassenhaus theorem: existence of complements](schur-zassenhaus-existence-of-complements.md)
- [Finite p-groups are solvable](../../finite-p-groups/composition-series-of-finite-p-groups/is-solvable.md)
- [Subgroups of nilpotent groups are nilpotent](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/subgroups-of-nilpotent-groups-are-nilpotent.md)
- [A finite p-group is nilpotent](../../finite-p-groups/basic-structure-of-finite-p-groups/a-finite-p-group-is-nilpotent.md)
- [A direct product of two nilpotent groups is nilpotent](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/a-direct-product-of-two-nilpotent-groups-is-nilpotent.md)
- [Lagrange's theorem](../../group-basics/lagrange-theorem.md)
- [Finite groups have subgroups of every prime-power order dividing their order (Sylow existence)](../../sylow-and-hall-subgroups/sylow-existence.md), for the order of $S$
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md), for $|K|=|\ker f|\,|B|$ and for the isomorphism of $H$ with $f(H)$

## Expansion

The proof uses that in the nilpotent group $B$ elements of order a power of $p$ commute with elements of order prime to $p$. A source check compares the statement with the treatment of Carter subgroups in the cited book.

## Sources

- B. Huppert, *Endliche Gruppen I*, Springer, 1967, Chapter VI, §12 (not read; unverified), for Carter subgroups, as background.

The statement and its proof are derived here.
