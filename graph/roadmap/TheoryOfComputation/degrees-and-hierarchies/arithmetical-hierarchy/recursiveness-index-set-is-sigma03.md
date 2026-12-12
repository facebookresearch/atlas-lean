# The index set of computable c.e. sets is Σ⁰₃

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages, write $W_e=\mathrm{dom}(\varphi_e)$, and use many-one reductions $\le_m$ and $\Gamma$-m-completeness as on the page on the [emptiness index set](emptiness-index-set-is-pi01-complete.md).

**Theorem.** The set $\mathrm{REC} = \{e \in \mathbb N : W_e \text{ is computable}\}$ is in [$\Sigma^0_3$](is-sigma.md). Indeed,

$$
e \in \mathrm{REC} \iff \exists e' \,\bigl(W_e \cup W_{e'} = \mathbb N \text{ and } W_e \cap W_{e'} = \emptyset\bigr),
$$

where the relation $W_e \cup W_{e'} = \mathbb N$ of $(e, e')$ is $\Pi^0_2$ and the relation $W_e \cap W_{e'} = \emptyset$ is $\Pi^0_1$.

## Depends on

- [The arithmetical class $\Pi_n$](is-pi.md)
- [The arithmetical class $\Sigma_n$](is-sigma.md)

## Proof depends on

- [A set is computable iff it and its complement are computably enumerable](computable-iff-c-e-and-co-c-e.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40 ("EMP, TOT, FIN, and REC"), the first part of the proof of Proposition 40.4; Proposition 7.5 for the equivalence.
