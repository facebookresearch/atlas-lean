# Raw sequents of dependent type theory

Let $(T_n)_{n\ge 0}$ and $(E_n)_{n\ge 0}$ be two arbitrary families of sets, serving as the type-expression and term-expression sets at arity $n$, respectively. A raw context of length $n$ is a tuple in $C_n=\prod_{0\le i<n}T_i$. Its entry at position $i$ is drawn from the type-expression set at arity $i$. The empty product $C_0$ contains just the empty tuple.

The set of raw sequents is the disjoint union over all nonnegative integers $n$ of the following five sets, tagged by sequent form:

- $C_n$ for context formation;
- $C_n\times T_n$ for type formation;
- $C_n\times E_n\times T_n$ for a term at a type;
- $C_n\times T_n\times T_n$ for equality of two types;
- $C_n\times E_n\times E_n\times T_n$ for equality of two terms at a common type.

The tags distinguish the forms even if the underlying sets coincide. Membership does not assert that the sequent is derivable.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vladimir Voevodsky, "Models, Interpretations and the Initiallity Conjectures", Bulletin of Symbolic Logic / Logic Colloquium 2017 Martin-Löf special session, extended abstract (August 2017 version), Section 1, pp. 4–5, forms (2)–(6), and p. 14, items (1)–(5), https://www.math.ias.edu/Voevodsky/files/files-annotated/Dropbox/Unfinished_papers/Type_systems/Notes_on_Type_Systems/2017_LC_Martin-Lof_special_session/BSL_extended_abstract.pdf.
