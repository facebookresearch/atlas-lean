# The calculus CommACT

$\mathbf{CommACT}$ is the finitary calculus obtained from $\mathbf{CommACT}_\omega$ by replacing its star rules with two axioms and an induction rule for the Kleene star.

$\mathbf{CommACT}$ has the formulas and sequents of [the infinitary calculus $\mathbf{CommACT}_\omega$](infinitary-commutative-action-logic-calculus.md), its axioms $\mathrm{Id}$, $\mathbf{0}L$ and $\mathbf{1}R$, and its rules $\mathbf{1}L$, ${\multimap}L$, ${\multimap}R$, ${\cdot}L$, ${\cdot}R$, ${\vee}L$, ${\vee}R$, ${\wedge}L$, ${\wedge}R$ and $\mathrm{Cut}$. In place of ${*}L_\omega$ and ${*}R_n$ it has the axioms and the rule

$$
{} \vdash A^* \ ({*}R_0), \qquad A, A^* \vdash A^* \ ({*}R_{\mathrm{ind}}), \qquad \frac{{} \vdash B \quad A, B \vdash B}{A^* \vdash B}\,{*}L_{\mathrm{ind}},
$$

for all formulas $A$ and $B$. The set of sequents *derivable* in $\mathbf{CommACT}$ is the smallest set of sequents that contains every instance of these axioms and is closed under these rules; every rule has finitely many premises, so derivations are finite trees.

## Depends on

- [The infinitary calculus CommACTω](infinitary-commutative-action-logic-calculus.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "This logic can be axiomatized, in the presence of Cut, by the following two axioms and an inductive rule for iteration … and the same rules for other connectives, as in $\mathbf{CommACT}_\omega$. This axiomatization of Kleene star exactly corresponds to its definition as $a^* = \min_\preceq \{ b \mid \mathbf{1} \preceq b \mbox{ and } a \cdot b \preceq b \}$." (Section 2.1, p. 5), and "This calculus for $\mathbf{CommACT}$, however, does not enjoy cut elimination, and there is no known cut-free formulation of $\mathbf{CommACT}$." (p. 6).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.1, pp. 5–6.
