# Undecidability in random 2-step nilpotent groups

For a group $G$, the *Diophantine problem* $\mathcal{D}(G)$ asks, given a finite system of equations in variables with constants from $G$ (written as words in a fixed finite generating set), whether the system has a solution in $G$. A *$\tau_2$-group* is a finitely generated, torsion-free, 2-step nilpotent group, that is, one in which every commutator $[x, y] = x^{-1}y^{-1}xy$ commutes with every element. In a presentation, $[A, C] = [C, C] = 1$ stands for the relations $[a_i, c_j] = 1$ and $[c_k, c_r] = 1$ for all indices $i, j, k, r$. A property of the random group $G$ below holds *asymptotically almost surely as $\ell \to \infty$* if the probability that $G$ has it tends to $1$ as $\ell \to \infty$. Here $\mathbb{Z}$ is the ring of integers with addition and multiplication. A structure $\mathcal{A}$ is *definable in $G$ by finite systems of equations* if, for some $k$, there is an injective map $\phi$ from $\mathcal{A}$ into $G^k$ such that the image of $\phi$ and the images under $\phi$ of the graphs of the operations of $\mathcal{A}$ are each the projection of the solution set of a finite system of equations over $G$.

Fix $n, m$ with $m \ge n - 1 \ge 1$, and choose a $\tau_2$-group $G = \langle a_1, \dots, a_n, c_1, \dots, c_m \mid [a_i, a_j] = \prod_{t=1}^{m} c_t^{\lambda_{t,i,j}}\ (1 \le i < j \le n),\ [A, C] = [C, C] = 1 \rangle$ by choosing the integers $\lambda_{t,i,j}$ uniformly with $|\lambda_{t,i,j}| \le \ell$. Then, asymptotically almost surely as $\ell \to \infty$, $\mathbb{Z}$ is definable in $G$ by finite systems of equations and $\mathcal{D}(G)$ is undecidable.

## Depends on

- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

- Define an element $g$ of a group $G$ to be centralizer-small if $C(g) = \{ g^t z \mid t \in \mathbb{Z}, z \in Z(G) \}$, where $C(g)$ is the set of elements of $G$ commuting with $g$ (Garreta, Miasnikov and Ovchinnikov 2017, Definition 3.1).
- Prove that if $\operatorname{rank}(M_{\ell}) = n-1$ for some $1 \le \ell \le n$, then $[a_{\ell},x] = 1$ if and only if $x = a_{\ell}^{\alpha_{\ell}(x)}c(x)$, and if additionally $\lambda_t^{\ell,k} \ne 0$ for some $t$ and $k \ne \ell$, then $Z(G) = C$ and $a_{\ell}$ is centralizer-small (Garreta, Miasnikov and Ovchinnikov 2017, Proposition 3.7).
- Prove that if $V = \{\mathbf{v}_1, \ldots, \mathbf{v}_s\}$ is a collection of linearly independent $1 \times t$ vectors with integer entries, $s \le t$ and $I \subseteq \mathbb{Z}$ is finite, then at most $|I|^s$ vectors in $I^t$ form a linearly dependent set together with the vectors in $V$, and at least $|I|^t - |I|^s$ vectors in $I^t$ form a linearly independent set together with the vectors in $V$ (Garreta, Miasnikov and Ovchinnikov 2017, Lemma 4.7).
- Prove that if $G$ is a $\tau_2$-group with Malcev basis $(A;C)$ and two non-commuting centralizer-small elements $a,b$, then $\mathbb{Z}$ is definable in $G$ by finite systems of equations and $\mathcal{D}(G)$ is undecidable (Garreta, Miasnikov and Ovchinnikov 2017, Theorem 3.2).
- Prove that if $\mathcal{A}$ is definable in $\mathcal{M}$ by finite systems of equations, then $\mathcal{D}(\mathcal{A})$ is reducible to $\mathcal{D}(\mathcal{M})$, and if $\mathcal{D}(\mathcal{A})$ is undecidable, then $\mathcal{D}(\mathcal{M})$ is undecidable (Garreta, Miasnikov and Ovchinnikov 2017, Corollary 2.6).

## Sources

- A. Garreta, A. Miasnikov and D. Ovchinnikov, "Random nilpotent groups, polycyclic presentations, and Diophantine problems", *Groups Complexity Cryptology*, 2017, doi:10.1515/gcc-2017-0007; read as arXiv:1612.02651v1, <https://arxiv.org/abs/1612.02651v1>: Theorem 4.8; Definition 3.1, Proposition 3.7, Lemma 4.7, Theorem 3.2 and Corollary 2.6.
