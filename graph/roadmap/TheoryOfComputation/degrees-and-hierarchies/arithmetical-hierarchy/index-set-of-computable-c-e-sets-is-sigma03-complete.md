# The index set of computable c.e. sets is Σ⁰₃-complete

Deciding whether the recursively enumerable set enumerated by a given program is in fact computable is $\Sigma^0_3$-complete under many-one reductions.

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages, write $W_e=\mathrm{dom}(\varphi_e)$, and use many-one reductions $\le_m$ and $\Gamma$-m-completeness as on the page on the [emptiness index set](emptiness-index-set-is-pi01-complete.md).

**Theorem.** The set

$$
\mathrm{REC}=\{e\in\mathbb N : W_e\text{ is computable}\}
$$

is $\Sigma^0_3$-m-complete (Proposition 40.4 of the notes).

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)

## Proof depends on

- [The index set of computable c.e. sets is Σ⁰₃](recursiveness-index-set-is-sigma03.md)
- [Every Σ⁰₃ set many-one reduces to the index set of computable c.e. sets](sigma03-sets-reduce-to-the-recursiveness-index-set.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40 ("EMP, TOT, FIN, and REC"), Proposition 40.4 and its proof.
- Hartley Rogers Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967 (reprinted by MIT Press, 1987), the standard reference for index sets in the arithmetical hierarchy; not read, cited beside the notes above.
