# Systems of equations are undecidable in every non-abelian free nilpotent group

No algorithm decides whether a finite system of equations with constants has a solution in a free nilpotent group of step $p \ge 2$ and rank $q \ge 2$; in particular in the Heisenberg group. A single equation in the Heisenberg group is decidable.

Let $N(p, q)$ be the free nilpotent group of step (class) $p \ge 2$ and rank $q \ge 2$, and let $H(\mathbb{Z})$ be the integer Heisenberg group, which is $N(2, 2)$. Let $\mathcal{EP}$ be the problem of deciding whether a finite system of equations with constants has a solution. Then (source):

1. $\mathcal{EP}$ is undecidable in $N(2, q)$ for every $q \ge 2$, in particular in $H(\mathbb{Z})$ (Theorem 4);
2. $\mathcal{EP}$ is undecidable in every free nilpotent group of step at least $3$ (Proposition 6).

By contrast, there is an algorithm deciding any single equation in $H(\mathbb{Z})$, and more generally in every finitely generated two-step nilpotent group whose commutator subgroup has rank one, that is, is virtually $\mathbb{Z}$ (Theorem 3). Earlier results recalled in the source: Roman'kov exhibited a four-step nilpotent group with undecidable $\mathcal{EP}$, and $\mathcal{EP}$ is undecidable in $N(2, q)$ for $q$ large (Durnev) and in $N(3, 2)$ (Truss).

## Depends on

- [Group](../../group-basics/group.md)
- [Free group of a variety on a finite set](../automorphisms-of-categories-of-relatively-free-g/relatively-free-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Integer polynomial equations reduce to quadratic systems](diophantine-quadratic-reduction.md)
- [Quadratic integer systems encode as equations in free class-two nilpotent groups](class-two-quadratic-system-encoding.md)
- [Top-weight commutators are multiplicative in the last two slots](top-commutator-last-two-slots.md)

## Expansion

The remaining proof step is the higher-class solvability equivalence in Proposition 6. For $p\ge 3$ and distinct free generators $a,b$ in $N(p,q)$, let $R$ be the left-nested commutator starting with $a$ followed by $p-3$ copies of $b$, with $R=a$ when $p=3$. The reduction uses $[R,b,b]$ for the constant term, $[R,b,y_j]$ for the linear terms, and $[R,y_j,y_k]$ for the quadratic terms. Last-slot and penultimate-slot multiplicativity are available, but the proof still needs to justify that the exponent in the $[R,b,b]$ basis direction gives exactly the prescribed integer polynomial for arbitrary input tuples, accounting for contributions omitted by the printed expansion. The converse must also be recorded: each integer solution lifts to a group solution by setting $y_j=b^{x_j}$.

## Sources

- M. Duchin, H. Liang and M. Shapiro, "Equations in nilpotent groups", Proceedings of the American Mathematical Society 143 (2015), no. 11, 4723–4731, https://doi.org/10.1090/proc/12630; read in arXiv:1401.2471v1, whose numbering is used here (Theorems 3 and 4 and Proposition 6 of arXiv:1401.2471v1).
