# Kozen’s proof system for the modal μ-calculus

Write $\vdash_{\mathrm{Koz}} A$ if the modal μ-calculus formula $A$ has a finite derivation with no premises in the following Hilbert system. Its propositional axioms are all substitution instances of classical propositional tautologies, with arbitrary modal μ-calculus formulas substituted for propositional letters. For each action label $a$ in the modal signature, it has the axiom scheme $[a](A\to B)\to([a]A\to[a]B)$ and the necessitation rule from $A$ to $[a]A$. It also has modus ponens, from $A$ and $A\to B$ to $B$. The diamond is read as the Boolean dual $\langle a\rangle A=\neg[a]\neg A$.

For a fixpoint variable $X$, write $F[B/X]$ for capture-avoiding substitution for the free occurrences of $X$ in $F$. Whenever those occurrences are positive (under an even number of negations after expanding Boolean abbreviations), the system includes the axiom $F[(\mu X.F)/X]\to\mu X.F$ and the rule from $F[B/X]\to B$ to $\mu X.F\to B$, for any formula $B$. With $\nu X.F$ read as the Boolean dual $\neg\mu X.(\neg(F[\neg X/X]))$, the dual axiom is $\nu X.F\to F[(\nu X.F)/X]$ and the dual rule is from $B\to F[B/X]$ to $B\to\nu X.F$.

## Depends on

- [Formulas of the modal μ-calculus](../mu-formula.md)

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, “Modal mu-calculi,” Handbook of Modal Logic, Elsevier (2007), pp. 721–756, doi:10.1016/S1570-2464(07)80015-2; authors’ preprint, Section 6, items (i)–(iii), p. 21.
