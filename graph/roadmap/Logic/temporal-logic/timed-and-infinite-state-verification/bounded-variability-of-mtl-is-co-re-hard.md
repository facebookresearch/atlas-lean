# Bounded variability of MTL over dense time for a given bound is undecidable

Over dense time, deciding whether all models of an MTL formula have variability bounded by a given v/V is hard for the co-r.e. sets, and so undecidable.

**Theorem (Furia and Spoletini).** Interpret [MTL](metric-temporal-logic.md) over timed words on $\mathbb R_{\ge 0}$ with the continuous semantics. Let $\mathrm{BV}_{\mathbb R_{\ge 0}}(v, V)$ be the problem: given an MTL formula $\varphi$, a natural number $v$ and a natural number $V \ge 1$ in binary, does every model of $\varphi$ have variability bounded by $v/V$? (The source lets $V$ range over $\mathbb T$; its hardness proof, Lemma 8, uses $V = 1$. For $V = 0$ and $v \ge 1$ every timed word has variability bounded by $v/0$, since timestamps strictly increase, so that case is trivial.) Then $\mathrm{BV}_{\mathbb R_{\ge 0}}(v, V)$ is $\Pi^0_1$-hard (co-r.e.-hard, Lemma 8 of the source); in particular it is undecidable.

## Depends on

- [Metric temporal logic](metric-temporal-logic.md)
- [The arithmetical class $\Pi_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Co-recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [The bounded counter problem for nondeterministic counter machines is Σ⁰₁-complete](bounded-counter-problem-is-sigma-0-1-complete.md)
- [Counter overflows reduce to violations of a given MTL variability bound](counter-overflows-reduce-to-mtl-variability.md)

## Proof depends on

None.

## Proof sketch

A counter overflow occurs exactly when the resulting formula has a model with more than $\beta$ events in some closed interval of length one. Thus the complement of the bounded counter problem reduces to $\mathrm{BV}_{\mathbb R_{\ge 0}}(v,V)$ by setting $v=\beta$ and $V=1$. This is a hardness claim only.

## Sources

- C. A. Furia and P. Spoletini, “Bounded Variability of Metric Temporal Logic”, [authors’ technical report](https://bugcounting.net/pubs/BoundedVarMTL-TR13.pdf), §§4.1, 4.2 and 5.1, the bounded-counter clause of Theorem 4 and Lemma 8.
- C. A. Furia and P. Spoletini, “Bounded variability of metric temporal logic”, *Annals of Mathematics and Artificial Intelligence* 80 (2017), pp. 283–316, [doi:10.1007/s10472-016-9532-8](https://doi.org/10.1007/s10472-016-9532-8), Theorem 18 and Lemma 23, for the published $n$-counter form of the hardness argument.
