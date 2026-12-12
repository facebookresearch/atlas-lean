# Typed applicative structures

A typed applicative structure gives each simple type a nonempty domain and interprets application by an abstract operation, without requiring the elements of function domains to be functions.

**Definition.** Fix the [simple types](../../../ComputerScience/type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md) over a set of base types. A *typed collection* $\mathcal D$ is a family of nonempty sets $\mathcal D_\alpha$, one for each type $\alpha$. A *typed function* $f\colon \mathcal D \to \mathcal E$ between typed collections is a family of functions $f^\alpha\colon \mathcal D_\alpha \to \mathcal E_\alpha$. A *(typed) applicative structure* is a pair $(\mathcal D, @)$ of a typed collection $\mathcal D$ and a family of functions $@^{\alpha\beta}\colon \mathcal D_{\alpha \to \beta} \times \mathcal D_\alpha \to \mathcal D_\beta$, one for each pair of types; $\mathcal D_\alpha$ is the *domain of type $\alpha$* and $@$ the *application operator*, written $f @ a$. Application of several arguments is iterated binary application.

## Depends on

- [Simple types](../../../ComputerScience/type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Definition 3.1 and Remark 3.3 (p. 1035).
