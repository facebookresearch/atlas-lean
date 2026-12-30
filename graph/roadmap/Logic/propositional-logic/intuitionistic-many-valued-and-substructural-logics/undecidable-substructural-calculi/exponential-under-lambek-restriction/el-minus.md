# The calculus EL⁻: an exponential under Lambek's restriction

Types are built from primitive types $p, q, r, \ldots$ by the left division $\backslash$, the right division $/$ and the unary exponential $!$. A type of the form $!B$ is a *bang-formula*; every other type is a *non-bang-formula*, even when $!$ occurs inside it. A *sequent* $\Pi \to A$ pairs a finite sequence $\Pi$ of types, its antecedent, with a type $A$, its succedent. Commas concatenate sequences, the letters $\Pi, \Delta, \Delta_1, \Delta_2$ stand for finite sequences of types, possibly empty, and for a sequence $\Gamma = B_1, \ldots, B_k$ of types, $!\Gamma$ is the sequence $!B_1, \ldots, !B_k$.

The calculus $\mathbf{EL}^-$ derives sequents from the axioms $A \to A$, one for each type $A$, by the following rules.

- $(\to \backslash)$ and $(\to /)$, each allowed only when $\Pi$ contains a non-bang-formula: from $A, \Pi \to B$ infer $\Pi \to A \backslash B$, and from $\Pi, A \to B$ infer $\Pi \to B / A$.
- $(\backslash \to)$ and $(/ \to)$: from $\Pi \to A$ and $\Delta_1, B, \Delta_2 \to C$ infer $\Delta_1, \Pi, A \backslash B, \Delta_2 \to C$, and from the same two premises infer $\Delta_1, B / A, \Pi, \Delta_2 \to C$.
- $(! \to)$, allowed only when $\Delta_1, \Delta_2$ contains a non-bang-formula: from $\Delta_1, A, \Delta_2 \to B$ infer $\Delta_1, !A, \Delta_2 \to B$.
- Weakening and contraction, at the left end of the antecedent: from $\Delta \to B$ infer $!A, \Delta \to B$, and from $!A, !A, \Delta \to B$ infer $!A, \Delta \to B$.
- Permutation of a bang-formula with a neighbouring type: from $\Delta_1, B, !A, \Delta_2 \to C$ infer $\Delta_1, !A, B, \Delta_2 \to C$, and from $\Delta_1, !B, A, \Delta_2 \to C$ infer $\Delta_1, A, !B, \Delta_2 \to C$.

No rule introduces $!$ in the succedent, and cut is not a rule. The right-division fragment $\mathbf{EL}^-_{/}$ has only the types built from primitive types by $/$ and $!$, the axioms for these types, and all the rules above except $(\to \backslash)$ and $(\backslash \to)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used: §1.1, p. 2 (types, sequents, the division rules, and one-division fragments as restrictions of the rules), §1.2, p. 3 (the exponential and the notation $!\Gamma$), §3, pp. 5–6 (non-bang-formulas and the axioms and rules of $\mathbf{EL}^-$, with no rule introducing $!$ on the right and no cut rule) and §9, p. 17 (the fragment $\mathbf{EL}^-_{/}$).
