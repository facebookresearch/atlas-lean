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

The source's claims beyond the statement above. The source presents this calculus, which includes $\mathrm{Cut}$, as an axiomatization of the logic of all commutative action lattices, and notes that its axioms and rule for the star match the definition of $a^*$ as the least $b$ with $\mathbf{1} \preceq b$ and $a \cdot b \preceq b$ (Section 2.1, p. 5). It adds that the calculus lacks cut elimination and that no cut-free calculus for $\mathbf{CommACT}$ is known (p. 6).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.1, pp. 5–6.
