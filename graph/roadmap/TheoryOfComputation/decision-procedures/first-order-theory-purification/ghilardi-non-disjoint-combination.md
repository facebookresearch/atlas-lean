# Ghilardi's model-theoretic combination of non-disjoint theories

Decision procedures for quantifier-free satisfiability in two theories that share a common subtheory can be combined when the shared theory is universal, effectively locally finite and has a model completion compatible with both theories.

**Theorem (Ghilardi, 2004).** Let $T_1$ and $T_2$ be first-order theories over signatures $\Sigma_1, \Sigma_2$ with $\Sigma_0 = \Sigma_1 \cap \Sigma_2$, and let $T_0$ be a universal $\Sigma_0$-theory with $T_0 \subseteq T_1 \cap T_2$. Suppose $T_0$ has a model completion $T_0^*$, that $T_i$ is $T_0$-compatible for $i = 1, 2$ (every model of $T_i$ embeds into a model of $T_i \cup T_0^*$), and that $T_0$ is effectively locally finite (finitely generated models are finite, with computable representatives of the finitely many $\Sigma_0$-types over finitely many constants). If quantifier-free satisfiability modulo $T_1$ and modulo $T_2$ are decidable, then quantifier-free satisfiability modulo $T_1 \cup T_2$ is decidable.

## Expansion

The proof generalizes the Nelson–Oppen method: after purification, one guesses a complete $\Sigma_0$-diagram of the shared constants, a finite object by local finiteness, and checks each pure part together with that diagram. Soundness uses an amalgamation argument: models of the two parts agreeing on the shared diagram are embedded, using $T_0$-compatibility, into models of $T_0^*$ which are then amalgamated by Robinson's joint consistency theorem applied over the model completion.

Key unstated prerequisites needed before this node is ready for formalization:

- Model completions of universal theories and $T_0$-compatibility
- Robinson's joint consistency theorem and amalgamation of models over a shared diagram

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Ghilardi, "Model-theoretic methods in combined constraint satisfiability", Journal of Automated Reasoning 33(3–4) (2004), 221–249, [doi:10.1007/s10817-004-6241-5](https://doi.org/10.1007/s10817-004-6241-5) (main combination theorem).
