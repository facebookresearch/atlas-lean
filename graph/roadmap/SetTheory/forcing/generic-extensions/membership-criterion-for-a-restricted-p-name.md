# Membership criterion for a restricted $P$-name

Let $M$ be a transitive model of ZFC and let $(P,\le,1_P)\in M$ be a forcing notion.
Write $N_P(u)$ for the predicate that the [rank recursion in $M$](rank-recursion-for-restricted-forcing-names-in-a-transitive-model.md)
accepts $u$ as a restricted $P$-name. Then for every $u\in M$,

$$
N_P(u)\quad\Longleftrightarrow\quad
\forall z\in u\;\exists v\in M\;\exists p\in P\;
\bigl(z=(v,p)\land N_P(v)\bigr).
$$

The pair $(v,p)$ is the Kuratowski ordered pair, with the name first and the condition
second. The witnesses may depend on $z$. There is no requirement that every condition
occur. For $u=\varnothing$ the test is vacuous. It concerns the set $u$ itself, not its
interpretation by a filter.

## Depends on

- [Rank recursion for restricted forcing names in a transitive model](rank-recursion-for-restricted-forcing-names-in-a-transitive-model.md)
- [Forcing notions and generic filters](generic-filter.md)
- [Relativization and transitive models of set theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-and-transitive-models.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [Ordered pair of sets](../../axiomatic-set-theory/ordered-pair.md)

## Proof depends on

- [The cumulative hierarchy in ZF](../../axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Sources

- For the restricted name convention: Alexandre Miquel, *An Introduction to Forcing*, Universidad de la República, Montevideo, 2014, Chapter 3, §§3.3.2–3.3.3, Definition 3.31 and Lemma 3.32 (not read; unverified).
- The membership criterion is derived here from the rank recursion.
