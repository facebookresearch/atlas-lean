# Evaluations of higher-order terms

A Σ-evaluation is an applicative structure together with a way of giving every term, under every assignment of values to its variables, a value of its type, compatibly with application and β-conversion.

**Assignments.** Let $(\mathcal D, @)$ be a [typed applicative structure](typed-applicative-structures.md) over the types of [higher-order terms](higher-order-terms.md). A *variable assignment* is a typed function $\varphi$ from the variables into $\mathcal D$. For a variable $X_\alpha$ and $a \in \mathcal D_\alpha$, $\varphi, [a/X]$ is the assignment that sends $X$ to $a$ and agrees with $\varphi$ elsewhere.

**Evaluations.** An *evaluation function* for $(\mathcal D, @)$ assigns to each variable assignment $\varphi$ a typed function $\mathcal E_\varphi$ from the formulae $\mathrm{wff}(\Sigma)$ into $\mathcal D$ such that, for all assignments $\varphi$ and $\psi$:

1. $\mathcal E_\varphi(X) = \varphi(X)$ for every variable $X$;
2. $\mathcal E_\varphi(F A) = \mathcal E_\varphi(F) @ \mathcal E_\varphi(A)$ for all $F \in \mathrm{wff}_{\alpha \to \beta}(\Sigma)$ and $A \in \mathrm{wff}_\alpha(\Sigma)$;
3. $\mathcal E_\varphi(A) = \mathcal E_\psi(A)$ whenever $\varphi$ and $\psi$ agree on the free variables of $A$;
4. $\mathcal E_\varphi(A) = \mathcal E_\varphi(A{\downarrow_\beta})$, where $A{\downarrow_\beta}$ is the β-normal form of $A$.

A *Σ-evaluation* is a triple $(\mathcal D, @, \mathcal E)$ of an applicative structure and an evaluation function for it. For a closed formula $A$ the value $\mathcal E_\varphi(A)$ does not depend on $\varphi$ and is written $\mathcal E(A)$.

## Depends on

- [Typed applicative structures](typed-applicative-structures.md)
- [Higher-order terms](higher-order-terms.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Definitions 3.17 and 3.18 (p. 1038), with the β-normal forms of Section 2.1 (p. 1029).
