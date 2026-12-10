# One completion step preserves equational consequence

Fix a ranked first-order signature and a countably infinite set of variables. Terms are finite trees; read each equation as universally closed over its free variables. For a state $(E,R)$, let $T(E,R)$ be $E$ together with the equations $l\approx r$ underlying the rules $l\to r$ of $R$. Fix either ordinary completion with its reduction ordering, or unfailing completion with a reduction ordering total on ground terms. If $(E,R)$ makes **one permitted step** to $(E',R')$ in the chosen calculus, then for every pair of terms $s,t$,

$$T(E,R)\models \forall\vec{x}\,(s\approx t)\quad\Longleftrightarrow\quad T(E',R')\models \forall\vec{x}\,(s\approx t).$$

Here $\vec{x}$ lists the variables in $s,t$. Consequence ranges over all algebras of the signature with nonempty carrier, not just ground terms or a particular interpretation. No fair, terminating or successful run is assumed.

## Proof sketch

In fact the two states have the same models. Fix an algebra. Orient changes only how an equation is recorded; Delete removes a reflexive equality. In Simplify-Eq, R-Simplify-Rule and L-Simplify-Rule the unchanged rules used for the rewrite force the replaced side and its replacement to have the same value for every assignment. Thus, in a model of the unchanged part, satisfying the old equation is equivalent to satisfying the new one. The left-side case moves the replacement to the equation set; it does not assert a new orientation.

For Deduce, the two branches of the overlap are obtained from instances of equations valid in the old model, inside term contexts. Their ends evaluate equally for every assignment. This proves the added equation; dropping it in the reverse direction is immediate. The same reasoning applies to a semi-critical overlap of equations in the unfailing rule, including at the root. Equality of model classes gives the displayed equivalence. It does not give equality of one-step rewrite relations.

## Depends on

- [Ordinary completion steps](knuth-bendix-completion.md)
- [The replacement Deduce rule for unfailing completion](unfailing-completion.md)
- [Universal equational consequence](../../equational-logic/equational-consequence-and-e-algebras.md)

## Proof depends on

- [Replacement of equals under substitution and in contexts (the one-step part of the proof)](../../equational-logic/equational-derivability-is-replacement-of-equals.md)

## Sources

- U. Waldmann, [*Automated Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20, §4.6, pp. 122–124, especially the overlap observation under Deduce on p. 123 and Lemma 4.33 on p. 124 (ordinary completion); §4.7, p. 128, the changed Deduce rule. The semi-critical case below is the corresponding argument, not an additional printed clause of Lemma 4.33.
