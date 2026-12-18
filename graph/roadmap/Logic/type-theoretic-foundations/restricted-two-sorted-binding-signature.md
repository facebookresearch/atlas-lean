# Restricted two-sorted binding signature

Use sort $0$ for terms and sort $1$ for types. A restricted two-sorted binding signature consists of a set $O$ of operation symbols and an arity assignment. For each $o\in O$ the assignment specifies $((b_i,s_i)_{0\le i<d},s)$, where $d$ is a nonnegative integer, each $b_i$ is a nonnegative integer, and each $s_i$ and $s$ belongs to $\{0,1\}$. The symbol has $d$ ordered arguments and result sort $s$. Argument $i$ has sort $s_i$ and binds $b_i$ variables within that argument, all of term sort, even when the argument itself has type sort. The arity specifies the counts but does not choose names for the bound variables.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vladimir Voevodsky, "Models, Interpretations and the Initiallity Conjectures", Bulletin of Symbolic Logic / Logic Colloquium 2017 Martin-Löf special session, extended abstract (August 2017 version), Section 1, p. 12, definition of a restricted two-sorted binding signature, https://www.math.ias.edu/Voevodsky/files/files-annotated/Dropbox/Unfinished_papers/Type_systems/Notes_on_Type_Systems/2017_LC_Martin-Lof_special_session/BSL_extended_abstract.pdf.
