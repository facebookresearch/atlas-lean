# Quotients by normal subgroups definable by equations are interpretable by equations

**Lemma (Garreta, Miasnikov and Ovchinnikov, Lemma 2.7).** Let $N$ be a normal subgroup of a group $G$. Suppose a finite system of group equations $\Sigma(t,\mathbf u)$, with constants in $G$, defines membership in $N$: for $t\in G$, the system has a solution in the auxiliary variables $\mathbf u$ exactly when $t\in N$. Then the quotient map $\pi:G\to G/N$ gives an interpretation of $G/N$ by equations in $G$.

The set of representatives is all of $G$, defined by the empty system. For $x,y,z\in G$, equality $\pi(x)=\pi(y)$ is tested by the solvability of $\Sigma(xy^{-1},\mathbf u)$, because it is equivalent to $xy^{-1}\in N$. Likewise, the multiplication relation $\pi(x)\pi(y)=\pi(z)$ is tested by the solvability of $\Sigma(xyz^{-1},\mathbf u)$, because it is equivalent to $xyz^{-1}\in N$. Thus both quotient equality and the graph of quotient multiplication are defined by finite systems on representatives, with auxiliary variables allowed.

## Depends on

- [Group](../../group-basics/group.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Sources

- A. Garreta, A. Miasnikov and D. Ovchinnikov, “Diophantine problems in solvable groups,” *Bulletin of Mathematical Sciences* 10(1), 2020, article 2050005, doi:10.1142/S1664360720500058; <https://arxiv.org/abs/1805.04085v2>, §2.1, Definition 2.3 (p. 9) and Lemma 2.7 (p. 10).
