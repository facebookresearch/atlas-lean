# Cut elimination for CommACTω

Every sequent derivable in $\mathbf{CommACT}_\omega$ has a derivation that does not use the cut rule.

**Theorem (Kuznetsov).** If a sequent is derivable in [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md), then it is derivable in $\mathbf{CommACT}_\omega$ without using $\mathrm{Cut}$.

## Depends on

- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "First we eliminate one cut on the bottom of a derivation, that is, show that if $\Pi \vdash A$ and $\Gamma, A \vdash C$ are cut-free derivable, then so is $\Gamma, \Pi \vdash C$. This is established by triple induction on the following parameters: (1) complexity of $A$; (2) depth of $\Pi \vdash A$; (3) depth of $\Gamma, A \vdash C$. See [18, Theorem 3.1] for details." (proof of Theorem 2, p. 5), where [18] is E. Palka, "An infinitary sequent system for the equational theory of *-continuous action lattices", *Fundamenta Informaticae* 78(2):295–309, 2007; the depth of a derivable sequent is the least ordinal $\alpha$ with the sequent in $S_\alpha$, the sets of sequents derivable by transfinite iteration of the rules (p. 5).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.1, Theorem 2 and its proof, p. 5.
