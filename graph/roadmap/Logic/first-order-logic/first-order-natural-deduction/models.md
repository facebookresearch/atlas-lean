# Soundness for theories

Let $L$ be a first-order language whose function symbols lie in universe $u$ and whose relation symbols lie in universe $v$, let $\alpha$ be a type of variables in universe $w$, and let $T$ be a theory of $L$, that is, a set of sentences. Regard each sentence of $T$ as a formula with free variables in $\alpha$; it has none. Suppose a formula $\varphi$ with free variables in $\alpha$ is [provable](provable.md) from these formulas, so that some finite list of them derives $\varphi$ in [natural deduction](derivable.md). Then $\varphi$ holds in every model $M$ of $T$ whose carrier is nonempty and lies in universe $\max(u, v, w)$, under every assignment $e \colon \alpha \to M$ of elements of $M$ to the variables in $\alpha$.

## Scope

The formal natural-deduction judgment uses decidable equality on the variable type $\alpha$; it does not require decidable equality on the carrier of a model.

This is soundness relative to the theory $T$, from provability to truth in its models. It is stated only for nonempty models with carriers in universe $\max(u, v, w)$. The [soundness of natural deduction](sound.md) for a finite list of hypotheses holds in every structure, under every assignment that satisfies the hypotheses.
