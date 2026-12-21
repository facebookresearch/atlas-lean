# The cofiniteness index set is Σ⁰₃-complete

The set of indices of programs whose domain is cofinite, that is, which fail to halt on only finitely many inputs, is $\Sigma^0_3$-complete under many-one reductions.

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages, write $W_e=\mathrm{dom}(\varphi_e)$, and use many-one reductions $\le_m$ and $\Gamma$-m-completeness as on the page on the [emptiness index set](emptiness-index-set-is-pi01-complete.md).

**Theorem.** The set

$$
\mathrm{COF}=\{e\in\mathbb N : \mathbb N\setminus W_e\text{ is finite}\}
$$

is $\Sigma^0_3$-m-complete (Proposition 40.3 of the notes).

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)
- [Codes with finite domain](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md)

## Proof depends on

- [The cofiniteness index set is in Σ⁰₃](cofiniteness-index-set-is-in-sigma03.md)
- [Normal form of Σ⁰₃ sets by a witness and infinitely many stages](sigma03-sets-are-exists-exists-infinitely-many.md)
- [Moving markers: cofinite exactly when ∃n ∃∞m P(n,m,x)](moving-marker-cofinite-sets.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40 ("EMP, TOT, FIN, and REC"), Proposition 40.3 and its proof, where the set is printed as $\{e:\overline{W_e}\text{ is finite}\}$.
- Hartley Rogers Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967 (reprinted by MIT Press, 1987), the standard reference for index sets in the arithmetical hierarchy; not read, cited beside the notes above.
