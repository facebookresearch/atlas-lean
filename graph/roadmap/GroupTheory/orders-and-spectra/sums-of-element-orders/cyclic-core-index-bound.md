# Lucchini's index bound for the core of a proper cyclic subgroup

Let $G$ be a finite group, let $A<G$ be a proper cyclic subgroup, and put

$$
K=\operatorname{Core}_G(A)=\bigcap_{g\in G}gAg^{-1}.
$$

Then

$$
[A:K]<[G:A].
$$

In particular, if $|A|\geq [G:A]$, then $K\neq 1$. Properness of $A$ is essential: taking $A=G$ would give the false inequality $1<1$.

## Depends on

- [Group](../../group-basics/group.md)
- [Cyclic subgroups](../../group-basics/cyclic-subgroup.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [The kernel of the action on cosets is the normal core](../../permutation-groups/group-actions/kernel-of-action-on-cosets-is-normal-core.md): $G/K$ acts faithfully and transitively on the $[G:A] \ge 2$ cosets of $A$, with point stabilizer $A/K$.
- [Cyclic point stabilizers are smaller than the degree](../../permutation-groups/finite-permutation-groups/cyclic-point-stabilizers-are-smaller-than-the-degree.md): applied to that action, it gives $[A:K] < [G:A]$.

## Sources

- A. Lucchini, *On the order of transitive permutation groups with cyclic point-stabilizer*, Rendiconti Lincei, Matematica e Applicazioni **9** (1998), 241–243.
- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), Theorem 1.3.
