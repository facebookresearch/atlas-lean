# The index set of computable c.e. sets is in Σ⁰₃

Fix a standard acceptable numbering $(\varphi_e)_{e\in\mathbb N}$ of the partial computable functions and write $W_e=\mathrm{dom}(\varphi_e)$.

**Theorem.** The set $\mathrm{REC} = \{e \in \mathbb N : W_e \text{ is computable}\}$ is in [$\Sigma^0_3$](is-sigma.md). Indeed,

$$
e \in \mathrm{REC} \iff \exists e' \,\bigl(W_e \cup W_{e'} = \mathbb N \text{ and } W_e \cap W_{e'} = \emptyset\bigr),
$$

where the relation $W_e \cup W_{e'} = \mathbb N$ of $(e, e')$ is $\Pi^0_2$ and the relation $W_e \cap W_{e'} = \emptyset$ is $\Pi^0_1$.

## Depends on

- [The arithmetical class $\Pi_n$](is-pi.md)
- [The arithmetical class $\Sigma_n$](is-sigma.md)

## Proof depends on

- [A predicate is computable iff it and its negation are recursively enumerable](../../computability/decidable-and-recognizable-predicates/computable-iff-c-e-and-co-c-e.md)
- [Monotonicity of the Π hierarchy](pi-mono.md)
- [The hierarchy is closed under computable precomposition](comp-closure.md)
- [Σₙ and Πₙ are closed under like quantifiers, conjunction and disjunction](sigma-pi-closed-under-like-quantifiers-and-connectives.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40 ("EMP, TOT, FIN, and REC"), the first part of the proof of Proposition 40.4; Proposition 7.5 for the equivalence.
