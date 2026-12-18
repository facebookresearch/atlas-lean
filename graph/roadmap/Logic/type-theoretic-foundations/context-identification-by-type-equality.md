# Context identification by type equality

Use the type-expression sets $T_n$ and raw context sets $C_n$ of the raw-sequent encoding. For each nonnegative integer $n$, fix a subset $B_n\subseteq C_n$ of contexts and a subset $Q_n\subseteq C_n\times T_n\times T_n$ representing the selected sequents with the type-equality tag. Put $B=\coprod_{n\ge 0}B_n$.

For $\Gamma=(A_0,\ldots,A_{m-1})\in B_m$ and $\Delta=(A'_0,\ldots,A'_{n-1})\in B_n$, define $\Gamma\sim\Delta$ to hold exactly when $m=n$ and, for every integer $0\le i<n$,

$$
((A_0,\ldots,A_{i-1}),A_i,A'_i)\in Q_i.
$$

The prefix at $i=0$ is the empty context. Both entries at position $i$ are compared over the prefix of $\Gamma$. For arbitrary choices of the subsets this defines only a binary relation; the quotient $B/{\sim}$ by its equivalence classes requires the relation to be reflexive, symmetric, and transitive on $B$.

## Depends on

- [Raw sequents of dependent type theory](raw-sequents-of-dependent-type-theory.md)

## Proof depends on

None.

## Sources

- Vladimir Voevodsky, "Models, Interpretations and the Initiallity Conjectures", Bulletin of Symbolic Logic / Logic Colloquium 2017 Martin-Löf special session, extended abstract (August 2017 version), Section 1, p. 15, context identification in displays (7)–(10), https://www.math.ias.edu/Voevodsky/files/files-annotated/Dropbox/Unfinished_papers/Type_systems/Notes_on_Type_Systems/2017_LC_Martin-Lof_special_session/BSL_extended_abstract.pdf.
