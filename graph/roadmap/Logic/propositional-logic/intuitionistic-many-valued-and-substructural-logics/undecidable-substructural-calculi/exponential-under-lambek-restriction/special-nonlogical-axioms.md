# The Lambek calculus with special non-logical axioms

The Lambek calculus $\mathbf{L}$ considered here has no product. Its types are built from primitive types $p, q, r, \ldots$ by $\backslash$ and $/$, and its sequents $\Pi \to A$ have a nonempty finite sequence $\Pi$ of types as antecedent and a type $A$ as succedent: this is Lambek's restriction. It derives sequents from the axioms $A \to A$, one for each type $A$, by the rules: from $A, \Pi \to B$ infer $\Pi \to A \backslash B$; from $\Pi, A \to B$ infer $\Pi \to B / A$; from $\Pi \to A$ and $\Delta_1, B, \Delta_2 \to C$ infer $\Delta_1, \Pi, A \backslash B, \Delta_2 \to C$, and from the same two premises infer $\Delta_1, B / A, \Pi, \Delta_2 \to C$. Commas concatenate sequences, and $\Delta_1, \Delta_2$ may be empty, but every antecedent, $\Pi$ included, is nonempty.

A *special non-logical axiom* is a sequent $p, q \to r$ or $p / q \to r$ with primitive types $p, q, r$. For a set $\mathcal A$ of special non-logical axioms, the calculus $\mathbf{L} + \mathcal A$ extends $\mathbf{L}$ by one rule for each member of $\mathcal A$, Buszkowski's rule for that axiom:

- for $p, q \to r$ in $\mathcal A$, the rule $(\mathrm{red}_1)$: from $\Pi_1 \to p$ and $\Pi_2 \to q$ infer $\Pi_1, \Pi_2 \to r$;
- for $p / q \to r$ in $\mathcal A$, the rule $(\mathrm{red}_2)$: from $\Pi, q \to p$, with $\Pi$ nonempty, infer $\Pi \to r$.

Cut is not a rule of $\mathbf{L} + \mathcal A$. The right-division fragment $\mathbf{L}_{/} + \mathcal A$ has only the types built from primitive types by $/$, the axioms for these types, and all the rules above except the two for $\backslash$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used: §1.1, p. 2 (types, sequents and the division rules, and one-division fragments as restrictions of the rules), §1.3, p. 3 (Lambek's restriction, which gives $\mathbf{L}$) and §8, pp. 16–17 (special non-logical axioms, the calculus $\mathbf{L} + \mathcal A$ with Buszkowski's rules $(\mathrm{red}_1)$ and $(\mathrm{red}_2)$, and the fragment $\mathbf{L}_{/}$).
