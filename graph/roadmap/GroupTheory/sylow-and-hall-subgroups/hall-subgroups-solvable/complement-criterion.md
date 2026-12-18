# Hall’s solvability criterion using Sylow complements

A finite group $G$ is solvable if and only if, for each prime $p$ dividing $|G|$, it has a Hall $p'$-subgroup. Thus the subgroups whose existence is tested have order $|G|/p^a$, where $p^a$ is the full $p$-part of $|G|$; they need not be normal.

## Depends on

- [Solvable group](../../soluble-finite-groups/solvable-group.md)
- [Hall π-subgroups](../hall-subgroups/is-hall-pi-subgroup-4.md)
- [Sylow systems of complements](system.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [Hall's theorem: soluble groups have Hall π-subgroups](../hall-subgroups/hall-subgroups-exist-in-soluble-groups.md)
- [Burnside's $p^a q^b$ theorem](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/burnside-paqb.md)
- [Sylow p-subgroups are conjugate](../sylow-theorems/sylow-subgroups-are-conjugate.md)
- [A group that embeds in a solvable group is solvable](../../soluble-finite-groups/derived-series-and-solvability/a-group-embedding-in-a-solvable-group-is-solvable.md)
- [Minimal normal subgroups of finite solvable groups are elementary abelian](../../soluble-finite-groups/derived-series-and-solvability/minimal-normal-subgroups-of-finite-solvable-groups-are-elementary-abelian.md)
- [An extension of solvable groups is solvable](../../soluble-finite-groups/derived-series-and-solvability/an-extension-of-solvable-groups-is-solvable.md)
- [Subgroup](../../group-basics/subgroup.md)

## Expansion

- Prove that if $H$ is a Hall $p'$-subgroup and $K$ a Hall $q'$-subgroup of a finite group $G$ with $q\ne p$, then $H\cap K$ is a Hall $q'$-subgroup of $H$ (stated without proof in Craven, 2012, proof of Theorem 2.10, p. 29).
- Find a source showing that if $H$ is a Hall $p'$-subgroup and $K$ a Hall $q'$-subgroup of a finite group $G$ with $q\ne p$, then $G=HK=\{hk:h\in H,\ k\in K\}$. The cited proof (Craven, 2012, Theorem 2.10, p. 29) gives $G=\langle H,K\rangle$, which is weaker than $G=HK$.
- Prove that if $M$ is a [subgroup](../../group-basics/subgroup.md) of $r$-power order in a finite group $G$ and $K\le G$ contains a Sylow $r$-subgroup of $G$, then $M$ lies in some conjugate of $K$ (stated without proof in Craven, 2012, proof of Theorem 2.10, p. 29).
- Prove that if $G=HK$ for [subgroups](../../group-basics/subgroup.md) $H,K$ and $M\le K$ is normalized by $H$, then every conjugate of $M$ in $G$ lies in $K$ (stated without proof in Craven, 2012, proof of Theorem 2.10, p. 29, whose argument uses only $G=\langle H,K\rangle$; the factorization it needs is the source asked for above).
- Prove that if $L$ is a Hall $\pi$-subgroup of a finite group $G$ and $N$ is a normal subgroup of $G$, then $LN/N$ is a Hall $\pi$-subgroup of $G/N$ (stated without proof in Craven, 2012, proof of Theorem 2.10, p. 29).

## Sources

- D. A. Craven, [*Finite Group Theory*](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf), Hilary Term 2012, §2.2, Theorem 2.10, p. 29.
- K. Conrad, [*Subgroup series I*](https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf), §5, Theorem 5.25 and the comment before Theorem 5.27, p. 22.
- D. A. Craven, *Finite Group Theory*, Hilary Term 2012, read in the Internet Archive capture of 12 January 2024 of the author's PDF of 20 October 2012, <https://web.archive.org/web/20240112215408id_/https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf> (SHA-256 014a62146a975217d8849743c921523808ae9bd7b0f35ddb14799464451e4568): §2.2, proof of Theorem 2.10, p. 29.
