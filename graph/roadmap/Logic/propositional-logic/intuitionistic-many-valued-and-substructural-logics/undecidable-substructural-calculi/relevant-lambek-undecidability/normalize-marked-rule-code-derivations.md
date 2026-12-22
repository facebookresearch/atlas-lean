# Normal form for right-division derivations with marked rule codes

Fix a finite set $\mathcal R$ of Buszkowski rules and a subset $\mathcal B\subseteq\mathcal G_{\mathcal R}$. Let $\Pi$ be a finite, possibly empty ordered list and $A$ a single formula, all built from primitive types using only right division. If $!\Gamma_{\mathcal B},\Pi\to A$ is derivable in ${!}\mathbf L^*_{/}$, where the prefix lists one marked copy of each member of $\mathcal B$, then $\mathcal B;\Pi\to A$ has a derivation in the set-based calculus with the following property: every marking step takes as its immediate premise the conclusion of a right-division left step and removes the very occurrence of the division formula introduced by that step. There are two possible shapes. For the code $(r/q)/p$, the first premise of the preceding division step has succedent $p$ and its second premise has $r/q$ at the indicated antecedent position. For the code $r/(p/q)$, those formulas are $p/q$ and $r$, respectively. In each case $p,q,r$ are the primitive types of the corresponding rule in $\mathcal R$ and need not be distinct.

## Depends on

- [Formula](../formula.md)
- [Lambek calculus with a relevant modality](../lambek-calculus-with-a-relevant-modality.md)
- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)
- [Formulas coding Buszkowski rules](buszkowski-rule-codes.md)
- [Right-division calculus with a set of marked antecedent formulas](right-division-marked-set-calculus.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", Formal Grammar 2015/2016, LNCS 9804, 240–256 (2016), doi:10.1007/978-3-662-53042-9_14. arXiv:1601.06303v4, §4, converse proof of Theorem 5, rule interchanges and the two resulting configurations, pp. 12–13.
