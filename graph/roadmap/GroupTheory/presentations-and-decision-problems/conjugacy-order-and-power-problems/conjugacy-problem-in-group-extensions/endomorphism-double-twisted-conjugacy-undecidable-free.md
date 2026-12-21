# The endomorphism double twisted conjugacy problem is undecidable in free groups of rank at least 32

For a free group $F_n$ of rank $n \ge 32$, no algorithm decides, given endomorphisms $\phi, \psi$ of $F_n$ and elements $u, v$, whether $u\, w^\phi = w^\psi\, v$ for some $w \in F_n$; yet the twisted conjugacy problem of $F_n$ is decidable.

The double twisted conjugacy problem for endomorphisms is undecidable in $F_n$ for $n \ge 32$. Here, for endomorphisms $\phi, \psi$ of a group $G$, elements $u, v \in G$ are $(\phi, \psi)$-double-twisted conjugate if there is $w \in G$ with $u\, w^\phi = w^\psi\, v$, where $w^\phi$ denotes the image of $w$ under $\phi$. The endomorphism double twisted conjugacy problem asks for an algorithm that decides this, given $\phi$ and $\psi$ (by the images of the generators) and $u, v$ (as words).

For a free group $F_n$ of rank $n \ge 32$, the endomorphism double twisted conjugacy problem is undecidable (Corollary 4.3 of the source).

Since free groups have decidable twisted conjugacy problem (Bogopolski, Martino, Maslakova and Ventura), free groups of rank at least 32 separate the two problems, answering a question of Ventura (Corollary 4.4). The source proves the same undecidability for the free solvable group $S_{m,n}$ of class $m \ge 3$ and rank $n$ at least a constant $N_{\mathrm{sol}}$, the least total number of generators and relators of a finite presentation of a solvable group with undecidable word problem (Corollary 4.6).

## Depends on

- [Group](../../../group-basics/group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)
- [Twisted conjugacy problem](twisted-conjugacy-problem.md)
- [Solvable word problem](../../word-problem-for-groups/word-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The generalized Post correspondence problem is undecidable in every group containing a non-abelian free subgroup](../../membership-and-equation-problems/post-correspondence-problem-for-groups/gpcp-undecidable-groups-with-free-subgroups.md)

## Expansion

In a relatively free group with basis $a_1, \dots, a_n$, an instance of $\mathrm{GPCP}_n$ with pairs $(g_i, h_i)$ and constant $a$ is the same as asking whether $a$ and $1$ are double twisted conjugate for the endomorphisms sending $a_i \mapsto g_i$ and $a_i \mapsto h_i$; so the endomorphism double twisted conjugacy problem is linear-time equivalent to $\mathrm{GPCP}_n(G)$ (Proposition 3.2 of the source). Undecidability of $\mathrm{GPCP}_n(F_n)$ for $n \ge 32$, obtained from Borisov's presentation with four generators and twelve relators of a group with undecidable word problem, then gives the result; for free solvable groups the source uses Kharlampovich's finitely presented solvable group with undecidable word problem.

- Prove that in a relatively free group with basis $a_1, \ldots, a_n$, an instance $(g_1, h_1), \ldots, (g_n, h_n)$ with constant $a$ of $\mathrm{GPCP}_n$ has a solution if and only if $a$ and $1$ are $(\phi, \psi)$-double-twisted conjugate for the endomorphisms $\phi$ and $\psi$ with $a_i^\phi = g_i$ and $a_i^\psi = h_i$ (stated without proof in Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, Proposition 3.2).
- Prove that the twisted conjugacy problem is decidable in finitely generated free groups (used without proof in Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, before Corollary 4.4, citing Bogopolski, Martino, Maslakova and Ventura, *The conjugacy problem is solvable in free-by-cyclic groups*, 2006).
- Prove that there is a finitely presented solvable group whose word problem is undecidable (used without proof in Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, before Corollary 4.6, citing Kharlampovich, *A finitely presented solvable group with unsolvable word problem*, 1981).
- Prove that $\mathrm{GPCP}_n(S_{m,n})$ is undecidable for the free solvable group $S_{m,n}$ of class $m \ge 3$ and rank $n \ge N_{\mathrm{sol}}$, where $N_{\mathrm{sol}}$ is the least total number of generators and relators of a finite presentation of a solvable group with undecidable word problem (stated without proof in Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, Corollary 4.6).

## Sources

- A. Myasnikov, A. Nikolaev and A. Ushakov, "The Post correspondence problem in groups", Journal of Group Theory 17 (2014), no. 6, 991–1008, https://doi.org/10.1515/jgth-2014-0022; read in arXiv:1310.5246v2 (Proposition 3.2 and Corollaries 4.3, 4.4 and 4.6 of arXiv:1310.5246v2).
- arXiv:1310.5246v2 (2013), read; published as A. Myasnikov, A. Nikolaev and A. Ushakov, *The Post correspondence problem in groups*, Journal of Group Theory 17(6) (2014), 991–1008. The step locators follow the arXiv version.
