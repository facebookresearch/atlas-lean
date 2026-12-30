# Each pure braid group is a split extension of the next smaller one by a free group

**Theorem (Artin; Fadell and Neuwirth; as presented by González-Meneses).** For every $n \ge 1$ there are an injective homomorphism $\iota : F_n \to P_{n+1}$ from the [free group](../../../free-groups/free-group.md) $F_n$ of rank $n$, a surjective homomorphism $\rho : P_{n+1} \to P_n$ whose kernel is $\iota(F_n)$, and a homomorphism $s : P_n \to P_{n+1}$ with $\rho \circ s = \mathrm{id}_{P_n}$. Here $P_n$ denotes the [pure braid group](pure-braid-group.md) with $n$ strands.

## Depends on

- [Pure braid group](pure-braid-group.md)
- [Free group](../../../free-groups/free-group.md)

## Proof depends on

None.

## Expansion

A good expansion adds pages for the model of braids as loops in configuration spaces of planar point sets, with the source's proof that this group of braids has Artin's presentation (Proposition 3.1, pp. 20–23) and that its pure braid group equals the kernel of the permutation map ((2.1), p. 12), and for the theorem of Fadell and Neuwirth that forgetting the last point is a locally trivial fibre bundle (Theorem 2.1, p. 12), together with the cross-section of that bundle that the source writes down (p. 13), from which the source obtains the sequence and its splitting.

## Remarks

The source's claims beyond the statement above. The map $\rho$ deletes the last strand of a pure braid, so its kernel is the set of pure braids that become trivial once the last strand is deleted, and $s$ adds a single strand that crosses none of the others (pp. 12–13). The source also gives $\iota$ on a free basis of $F_n$ by explicit braids (p. 12).

## Sources

- J. González-Meneses, *Basic results on braid groups*, Annales Mathématiques Blaise Pascal 18(1) (2011), 15–59, doi:10.5802/ambp.293 (not read; unverified), read as arXiv:1010.0321v1, <https://arxiv.org/abs/1010.0321v1>: §2, pp. 12–13: the sequence (2.2), exact, with the maps $\iota$ and $\rho$, which the source says Artin already knew (its reference [2]: E. Artin, *Theorie der Zöpfe*, Abh. Math. Sem. Hamburg 4 (1925), 47–72 (not read; unverified)), its splitting, derived from Theorem 2.1, which is credited there to its reference [31]: E. Fadell and L. Neuwirth, *Configuration spaces*, Math. Scand. 10 (1962), 111–118 (not read; unverified), and the group section $s$. The source takes the explicit cross-section from its reference [68]: L. Paris, *Braid groups and Artin groups*, in *Handbook of Teichmüller theory*, Vol. II, IRMA Lect. Math. Theor. Phys. 13, Eur. Math. Soc., 2009, 389–451 (not read; unverified). The source defines pure braid groups through loops in spaces of ordered configurations of finitely many points of $\mathbb{C}$ (Definition 1.1, p. 3), proves that the braid group has Artin's presentation (Proposition 3.1, p. 20) and identifies the pure braid group with the kernel of the permutation map ((2.1), p. 12); the page states the result for the groups of the linked pages.
