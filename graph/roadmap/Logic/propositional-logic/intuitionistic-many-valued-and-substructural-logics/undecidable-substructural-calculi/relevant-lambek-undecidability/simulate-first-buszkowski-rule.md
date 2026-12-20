# Marked-code simulation of the first Buszkowski rule

Let $\mathcal R$ be a finite set of Buszkowski rules containing a first-form rule with premise succedents $p,q$ in that order and conclusion succedent $r$. The primitive types $p,q,r$ need not be distinct. Put $K=(r/q)/p$. Let $\mathcal S,\mathcal T\subseteq\mathcal G_{\mathcal R}$ and let $\Pi_1,\Pi_2$ be finite, possibly empty sequences of formulas built from primitive types using only right division. If $!\Gamma_{\mathcal S},\Pi_1\to p$ and $!\Gamma_{\mathcal T},\Pi_2\to q$ are derivable in ${!}\mathbf L^*_{/}$, then so is $!\Gamma_{\mathcal S\cup\mathcal T\cup\{K\}},\Pi_1,\Pi_2\to r$. Each marked prefix lists one marked copy of each member of its indexing set, in any order.

## Depends on

- [Formula](../formula.md)
- [Lambek calculus with a relevant modality](../lambek-calculus-with-a-relevant-modality.md)
- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)
- [Formulas coding Buszkowski rules](buszkowski-rule-codes.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", Formal Grammar 2015/2016, LNCS 9804, 240–256 (2016), doi:10.1007/978-3-662-53042-9_14. arXiv:1601.06303v4, §4, forward proof of Theorem 5, first rule case, p. 11.
