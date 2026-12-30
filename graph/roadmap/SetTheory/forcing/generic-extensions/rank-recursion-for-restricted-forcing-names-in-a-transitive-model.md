# Rank recursion for restricted forcing names in a transitive model

Let $M$ be a transitive model of ZFC and let $(P,\le,1_P)\in M$ be a forcing notion.
The following recursion takes place in $M$. Write $V_\alpha^M$ for the stage of the
cumulative hierarchy computed in $M$ at an ordinal $\alpha$ of $M$. The rank of $u\in M$
is the least $\alpha$ such that $u\in V_{\alpha+1}^M$.

Define functions $F_\alpha:V_\alpha^M\to\{0,1\}$, with $1$ meaning true and $0$ false.
Start with the empty function $F_0$. At a nonzero limit ordinal $\lambda$, put
$F_\lambda=\bigcup_{\xi<\lambda}F_\xi$. At a successor stage, extend $F_\alpha$ without
changing its values. For each $u\in V_{\alpha+1}^M\setminus V_\alpha^M$, set

$$
F_{\alpha+1}(u)=1
\quad\Longleftrightarrow\quad
\forall z\in u\;\exists v\in V_\alpha^M\;\exists p\in P\;
\bigl(z=(v,p)\land F_\alpha(v)=1\bigr).
$$

Here $(v,p)=\{\{v\},\{v,p\}\}$ is the Kuratowski ordered pair. For $u\in M$ of rank
$\alpha$, call $u$ a *restricted $P$-name* if $F_{\alpha+1}(u)=1$. Only the sequence of
stages through $\alpha+1$ is needed for this test. In particular, the empty set passes
the test at stage $1$.

## Depends on

- [Forcing notions and generic filters](generic-filter.md)
- [Relativization and transitive models of set theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-and-transitive-models.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [Ordered pair of sets](../../axiomatic-set-theory/ordered-pair.md)
- [The cumulative hierarchy in ZF](../../axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Proof depends on

- [Foundation holds if and only if every set lies in the cumulative hierarchy](../../axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/foundation-iff-every-set-in-cumulative-hierarchy.md)
- [Least ordinals in ZF without Foundation](../../axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/least-ordinal-in-zf-without-foundation.md)

## Sources

- For the restricted name convention: Alexandre Miquel, *An Introduction to Forcing*, Universidad de la República, Montevideo, 2014, Chapter 3, §§3.3.2–3.3.3, Definition 3.31 and Lemma 3.32 (not read; unverified).
- The formulation by truth values on successive ranks is derived here.
