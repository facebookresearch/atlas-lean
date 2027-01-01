# Undecidability for a fixed pair of second-order equations with one ground parameter

**Corollary 15 (Levy and Veanes).** There are fixed choices of the alphabet, auxiliary constants and ground rules in the [machine-acceptance equations](machine-acceptance-equation-pair.md) for which the following problem is undecidable. Given a ground term $t$ over the fixed finite signature of the construction, decide whether the two equations

$$
S_{\mathrm{sp}}(t,F),\qquad S_{\mathrm{mv}}(F,G)
$$

have a common [second-order unifier](second-order-unification-problems.md).

The only input is $t$, the value of the individual parameter. It occurs outside the arguments of the two function variables $F$ and $G$. Their arities and all their argument tuples are fixed. The arguments are ground terms of depth at most $2$, with constants of depth $0$ and a compound term one level deeper than its deepest child. There is no depth bound on $t$.

## Depends on

- [The two equations of the machine-acceptance encoding](machine-acceptance-equation-pair.md)
- [Second-order unification problems](second-order-unification-problems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [List form of unifiers of the reachability equation](rewrite-equation-unifier-normal-form.md)
- [The shared function variable uses only the word and train constructors](machine-unifier-signature-restriction.md)
- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [The restricted machine evaluates like the original](../../../TheoryOfComputation/turing-machines/single-tape/restricting-a-single-tape-machine-to-a-supportin/eval-restrict.md)
- [The rewriting system simulating a Turing machine](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/rules.md)
- [The rules for one transition](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/rules-for.md)
- [One-step string rewriting](../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/step.md)
- [A single-tape machine halts iff its start word rewrites to the halting word](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/tm0-halts-on-iff-derives.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

1. Establish Lemma 12 for the fixed deterministic machine: there is a finite ground rewrite system in which the ground terms over the move signature that reduce to the empty train are exactly the [move-trains](machine-move-train-encoding.md). This requires regularity of the padded one-step relation and the Train Lemma.
2. Establish both directions of Theorem 14 for the fixed machine, which erases its tape before accepting: it accepts an input if and only if the two equations have a common unifier when $t$ encodes the initial configuration on that input. The prerequisites include the list form of unifiers (Lemma 1), Levy and Veanes' Lemma 2 for the move equation $S_{\mathrm{mv}}(F,G)$ and the signature restriction on $F$ (Lemma 13).
3. Establish Corollary 15 for a fixed universal machine of this kind with an undecidable acceptance language. Specify the computable map from inputs to ground terms encoding the initial configurations and verify the depth bound on the fixed argument tuples, including the rule sides from Lemma 12.

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy, whose numbering is used here: Sections 6.2–6.3 (Lemma 12, definitions of the shifted-pairing and move equations, Lemma 13, Theorem 14 and Corollary 15).
