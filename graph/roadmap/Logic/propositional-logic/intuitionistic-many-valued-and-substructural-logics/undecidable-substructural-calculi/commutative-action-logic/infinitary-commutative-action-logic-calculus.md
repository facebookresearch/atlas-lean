# The infinitary calculus CommACTω

$\mathbf{CommACT}_\omega$ is a sequent calculus on multisets of formulas, with an $\omega$-rule for the Kleene star in the antecedent.

**Formulas and sequents.** Formulas are built from a countable set $\mathrm{Var}$ of variables and the constants $\mathbf{0}$ and $\mathbf{1}$ with the binary connectives $\multimap$, $\cdot$, $\vee$ and $\wedge$ and the unary connective ${}^*$. A *sequent* is an expression $\Gamma \vdash A$, where $\Gamma$ is a finite multiset of formulas (the number of occurrences counts, their order does not; $\Gamma$ may be empty) and $A$ is a formula. Below, $\Gamma, \Pi, \Delta, \Pi_i$ are multisets, $A, B, C$ are formulas, a comma is multiset union, and $A^n$ is the multiset of $n$ copies of $A$.

**Axioms and rules.** The axioms are

$$
A \vdash A \ (\mathrm{Id}), \qquad \Gamma, \mathbf{0} \vdash C \ (\mathbf{0}L), \qquad {} \vdash \mathbf{1} \ (\mathbf{1}R),
$$

and the rules are

$$
\frac{\Gamma \vdash C}{\Gamma, \mathbf{1} \vdash C}\,\mathbf{1}L, \qquad
\frac{\Pi \vdash A \quad \Gamma, B \vdash C}{\Gamma, \Pi, A \multimap B \vdash C}\,{\multimap}L, \qquad
\frac{A, \Pi \vdash B}{\Pi \vdash A \multimap B}\,{\multimap}R,
$$

$$
\frac{\Gamma, A, B \vdash C}{\Gamma, A \cdot B \vdash C}\,{\cdot}L, \qquad
\frac{\Pi \vdash A \quad \Delta \vdash B}{\Pi, \Delta \vdash A \cdot B}\,{\cdot}R, \qquad
\frac{\Gamma, A \vdash C \quad \Gamma, B \vdash C}{\Gamma, A \vee B \vdash C}\,{\vee}L,
$$

$$
\frac{\Pi \vdash A}{\Pi \vdash A \vee B}\,{\vee}R, \qquad
\frac{\Pi \vdash B}{\Pi \vdash A \vee B}\,{\vee}R, \qquad
\frac{\Gamma, A \vdash C}{\Gamma, A \wedge B \vdash C}\,{\wedge}L, \qquad
\frac{\Gamma, B \vdash C}{\Gamma, A \wedge B \vdash C}\,{\wedge}L, \qquad
\frac{\Pi \vdash A \quad \Pi \vdash B}{\Pi \vdash A \wedge B}\,{\wedge}R,
$$

$$
\frac{\big(\Gamma, A^n \vdash C\big)_{n = 0}^{\infty}}{\Gamma, A^* \vdash C}\,{*}L_\omega, \qquad
\frac{\Pi_1 \vdash A \quad \ldots \quad \Pi_n \vdash A}{\Pi_1, \ldots, \Pi_n \vdash A^*}\,{*}R_n \ (n \geq 0), \qquad
\frac{\Pi \vdash A \quad \Gamma, A \vdash C}{\Gamma, \Pi \vdash C}\,\mathrm{Cut}.
$$

The set of sequents *derivable* in $\mathbf{CommACT}_\omega$ is the smallest set of sequents that contains every instance of the axioms and is closed under the rules. A derivation may branch infinitely at ${*}L_\omega$ but has no infinite path.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Since the product is commutative, the formula built with the mirrored residual from $B$ and $A$ is equivalent to $A \multimap B$, which is why the calculus has a single residual (Section 2.1, p. 4); and the calculus is the commutative counterpart of Palka's calculus for $\mathbf{ACT}_\omega$ (p. 3).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.1, pp. 3–4.
