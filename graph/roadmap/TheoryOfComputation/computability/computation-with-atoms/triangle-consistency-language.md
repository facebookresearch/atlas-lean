# The triangle consistency language

Two [triangles over equality atoms](triangle-classes-over-equality-atoms.md) have a *conflict* when they share a side set but orient that side set in opposite directions. A finite sequence of triangles is *nonconflicting* when no two of its members have a conflict.

The *triangle consistency language* $L$ has the $\approx$-triangles as its alphabet. A word $\ell_1\cdots\ell_n$ of $\approx$-triangles belongs to $L$ exactly when there are triangles $\tau_i\in\ell_i$ forming a nonconflicting sequence. In particular, the empty word belongs to $L$. Membership depends only on the set of letters occurring in a word, not on their order or multiplicity.

## Depends on

- [Triangle classes over equality atoms](triangle-classes-over-equality-atoms.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, B. Klin, S. Lasota and S. Toruńczyk, “Turing Machines with Atoms”, *LICS 2013*, [doi:10.1109/LICS.2013.24](https://doi.org/10.1109/LICS.2013.24), §III-A, “The language”.
