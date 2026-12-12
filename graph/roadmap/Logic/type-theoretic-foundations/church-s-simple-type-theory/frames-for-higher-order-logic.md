# Frames for higher-order logic

A frame is an applicative structure whose function domains consist of genuine functions, applied by ordinary function application.

**Definition.** A [typed applicative structure](typed-applicative-structures.md) $(\mathcal D, @)$ is a *frame* if, for all types $\alpha$ and $\beta$, $\mathcal D_{\alpha \to \beta}$ is a set of functions from $\mathcal D_\alpha$ to $\mathcal D_\beta$ and $@^{\alpha\beta}$ is function application, $f @ a = f(a)$. A Σ-evaluation or Σ-model is *over a frame* if its applicative structure is a frame.

## Depends on

- [Typed applicative structures](typed-applicative-structures.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Definition 3.4 (p. 1035), with the phrase "over a frame" from Definitions 3.18 and 3.41 (pp. 1038 and 1045).
