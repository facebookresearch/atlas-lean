# Adding at least ℵ₂ Cohen reals violates CH in the extension

Let $M$ be an externally countable transitive set model of ZFC. Choose in $M$ an ordinal $\lambda\geq\omega_2^M$ and let $G$ be $M$-generic for the partial order of finite partial functions from $\lambda\times\omega$ to $2$, ordered by reverse inclusion in $M$. Then

$$
M[G]\models 2^{\aleph_0}\geq\aleph_2.
$$

In particular, [CH is false in this extension](../../axiomatic-set-theory/zermelo-fraenkel-axioms/continuum-hypothesis-in-a-model.md). The coordinates of the generic function supply distinct reals, and the countable chain condition preserves the ground model's cardinals. The conclusion does not compare ambient cardinals or assert that an externally countable transitive model exists.

## Depends on

- [The generic model theorem](generic-model-theorem.md)
- [Valuation of forcing names and the generic extension](valuation-of-forcing-names.md)
- [Generic filter over the ground model](generic-filter.md)
- [Cohen forcing Fn(I, 2, ℵ₀)](cohen-forcing-conditions.md)
- [Truth of CH in a model](../../axiomatic-set-theory/zermelo-fraenkel-axioms/continuum-hypothesis-in-a-model.md)

## Proof depends on

- [Cohen forcing has the countable chain condition](cohen-forcing-is-ccc.md)
- [Forcing with a ccc partial order preserves cardinals](ccc-forcing-preserves-cardinals.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 13 (models for $\lnot$CH: $\lambda$-fold Cohen forcing for
  $\lambda \in [\omega_2^M, \mathrm{On} \cap M)$, claims (1) and (2), Theorem 77, Lemma 78 and the
  computation $\mathrm{card}^{M[G]}(\mathbb{R}) \ge \mathrm{card}^{M[G]}(\lambda) \ge \omega_2^{M[G]}$),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
