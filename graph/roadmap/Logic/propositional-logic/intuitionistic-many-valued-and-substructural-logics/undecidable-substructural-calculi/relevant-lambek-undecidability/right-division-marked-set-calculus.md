# Right-division calculus with a set of marked antecedent formulas

A judgment $\mathcal S;\Pi\to C$ records a finite set $\mathcal S$ of formulas to be marked by $!$, an ordered antecedent list $\Pi$, and a succedent $C$. The formulas in $\mathcal S$, $\Pi$, and $C$ are built from primitive types using only right division. All antecedent lists below are finite and may be empty; commas concatenate lists. The only initial judgments are $\varnothing;p\to p$ for primitive types $p$. Derivations are finite trees built from these initial judgments by the following three rules, in order: right-division right, right-division left, and marking.

$$
\frac{\mathcal S;\Pi,E\to D}{\mathcal S;\Pi\to D/E}
\qquad
\frac{\mathcal S;\Pi\to E\qquad\mathcal T;\Delta_1,D,\Delta_2\to C}{\mathcal S\cup\mathcal T;\Delta_1,D/E,\Pi,\Delta_2\to C}
\qquad
\frac{\mathcal S;\Delta_1,D,\Delta_2\to C}{\mathcal S\cup\{D\};\Delta_1,\Delta_2\to C}.
$$

Here $D,E,C$ range over the same formulas and $\mathcal S,\mathcal T$ over all finite sets of them, including the empty set. Marking removes the indicated occurrence of $D$ from the ordered list, even if $D$ is already in $\mathcal S$.

## Depends on

- [Formula](../formula.md)
- [Lambek calculus with a relevant modality](../lambek-calculus-with-a-relevant-modality.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", Formal Grammar 2015/2016, LNCS 9804, 240–256 (2016), doi:10.1007/978-3-662-53042-9_14. arXiv:1601.06303v4, §4, converse proof of Theorem 5, simplified calculus, p. 12.
