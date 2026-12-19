# Cut elimination for CommACTω

Every sequent derivable in $\mathbf{CommACT}_\omega$ has a derivation that does not use the cut rule.

**Theorem (Kuznetsov).** If a sequent is derivable in [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md), then it is derivable in $\mathbf{CommACT}_\omega$ without using $\mathrm{Cut}$.

## Depends on

- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The proof of Theorem 2 first removes a single cut at the root of a derivation: cut-free derivations of $\Pi \vdash A$ and of $\Gamma, A \vdash C$ give one of $\Gamma, \Pi \vdash C$, by an induction on three parameters, namely the complexity of $A$ and the depths of the two premises, for whose details the source refers to [18, Theorem 3.1] (p. 5), where [18] is E. Palka, *An infinitary sequent system for the equational theory of ∗-continuous action lattices*, Fundamenta Informaticae 78(2):295–309, 2007; the depth of a derivable sequent is the least ordinal $\alpha$ with the sequent in $S_\alpha$, the sets of sequents derivable by transfinite iteration of the rules (p. 5).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.1, Theorem 2 and its proof, p. 5.
