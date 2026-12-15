# Positive relations of automaton groups are undecidable

No algorithm decides, given an invertible complete automaton, whether some nonempty product of its states, without inverse states, acts as the identity.

Let $\mathcal{T} = (Q, \Sigma, \delta)$ be a G-automaton, that is, a complete and inverse-deterministic [S-automaton](automaton-semigroups.md), generating the automaton group $\mathscr{G}(\mathcal{T})$. The set of *positive relations* of $\mathscr{G}(\mathcal{T})$ with respect to $\mathcal{T}$ is

$$
\mathcal{P}(\mathcal{T}) = \{ \boldsymbol{q} \in Q^+ : \boldsymbol{q} = 1 \text{ in } \mathscr{G}(\mathcal{T}) \},
$$

the set of nonempty state sequences, not containing states of the inverse automaton, that act as the identity.

**Theorem (D'Angeli, Rodaro and Wächter).** It is undecidable, given a G-automaton $\mathcal{T}$, whether $\mathcal{P}(\mathcal{T}) = \varnothing$ (Theorem 3.7 of arXiv:1712.07408v3).

Positive relations depend on the generating automaton, not only on the group. If $\mathcal{P}(\mathcal{T}) = \varnothing$, the semigroup $\mathscr{S}(\mathcal{T})$ is torsion-free. The source also shows that $\mathcal{P}(\mathcal{T})$ is empty exactly when all directed positive orbital graphs centered at non-singular points of $\Sigma^\omega$ are acyclic, so that acyclicity of these orbital graphs is undecidable as well.

## Depends on

- [Automaton semigroups and monoids](automaton-semigroups.md)
- [Group](../../group-basics/group.md)
- [Mealy machine](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/mealy-machine.md)
- [Automaton group](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/finite-state-automorphisms-of-rooted-trees/automaton-actions/automaton-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Affine transformation automata](affine-transformation-automata.md)
- [Matrix relations and affine automaton relations](matrix-relations-and-affine-automaton-relations.md)
- [Free group](../../free-groups/free-group.md)

## Expansion

- Define the Identity Correspondence Problem as deciding, for a nonnegative integer $m$ and pairs $(s_i,t_i)$ for $1\le i\le m$ in the [free group](../../free-groups/free-group.md) on $\{a,b\}$, whether there are an integer $k\ge1$ and indices $l_1,\ldots,l_k\in\{1,\ldots,m\}$ with $s_{l_1}\cdots s_{l_k}=t_{l_1}\cdots t_{l_k}=1$ (D'Angeli, Rodaro and Wächter, Section 3, proof of Theorem 3.7).
- Prove that the Identity Correspondence Problem is undecidable (Bell and Potapov, Theorem 11, used without proof in D'Angeli, Rodaro and Wächter, Section 3, proof of Theorem 3.7).
- Prove that the map $\rho$ from the free group on $\{a,b\}$ into $\mathrm{SL}_2(\mathbb Z)$ specified by $\rho(a)=\begin{pmatrix}1&2\\0&1\end{pmatrix}$ and $\rho(b)=\begin{pmatrix}1&0\\2&1\end{pmatrix}$ is an injective homomorphism (used without proof in D'Angeli, Rodaro and Wächter, Section 3, proof of Theorem 3.7).

## Sources

- D. D'Angeli, E. Rodaro and J. P. Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", *Israel Journal of Mathematics* 237 (2020), 15–52, doi:10.1007/s11856-020-1972-5; read as arXiv:1712.07408v3, <https://arxiv.org/abs/1712.07408v3>: the definition of $\mathcal{P}(\mathcal{T})$ in Section 3, Theorem 3.7 with its proof, and the abstract, in the numbering of arXiv:1712.07408v3. The erratum included in that version withdraws the freeness results Proposition 3.9, Theorem 3.12 and Corollaries 3.13 and 3.14, not Theorem 3.7.
