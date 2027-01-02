# Higher-order terms

The terms of Church's simple type theory are typed λ-terms over variables and the typed constants of a signature, taken up to renaming of bound variables and compared by β-conversion.

**Types.** The types are the [simple types](../../../ComputerScience/type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md) over the two base types $o$ (truth values) and $\iota$ (individuals): they are generated freely from $o$ and $\iota$ by forming $\alpha \to \beta$.

**Terms.** For each type $\alpha$ there is a countably infinite set $\mathcal V_\alpha$ of variables of type $\alpha$. A *signature* $\Sigma$ is a set of typed constants. The *formulae* (or *terms*) over $\Sigma$ are built from variables and constants by application, which forms $F A$ of type $\beta$ from $F$ of type $\alpha \to \beta$ and $A$ of type $\alpha$, and by λ-abstraction, which forms $\lambda X_\alpha A$ of type $\alpha \to \beta$ from a variable $X_\alpha$ and $A$ of type $\beta$. $\mathrm{wff}_\alpha(\Sigma)$ is the set of formulae of type $\alpha$. Free and bound variables and closed formulae have their usual meaning. Alphabetic variants are identified, and substitution $[A/X]$ renames bound variables to avoid capture.

**β-conversion.** β-reduction rewrites $(\lambda X A) B$ to $[B/X] A$ inside any formula. Two formulae are *β-equal*, $A \equiv_\beta B$, when one is obtained from the other by a sequence of β-reduction and β-expansion steps.

## Depends on

- [Simple types](../../../ComputerScience/type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Section 2.1 (p. 1029, types, formulae, alphabetic variants, substitution and β-conversion) and the first sentence of Section 2.2 (p. 1029, the base types $o$ and $\iota$).
