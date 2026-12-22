# Second-order unification with two second-order variables is undecidable

Over a suitable finite signature, second-order unification stays undecidable for systems with at most two second-order variables and no first-order variables, even when all arguments of variables are ground terms of bounded depth and the second-order variables occur at most five times.

**Theorem (Levy and Veanes).** There are an integer $n$ and a finite signature with at least one constant over which [second-order unification](second-order-unification-problems.md), with function variables as the second-order variables and individual variables as the first-order variables, is undecidable for systems of equations in which

1. the arguments of all variables are ground terms,
2. these arguments have depth less than $n$,
3. all variables have arity less than $n$,
4. second-order variables have at most five occurrences in total, and
5. there are at most two second-order variables and no first-order variables.

This is case (b) of Corollary 16 of the source; conditions 1–4 are common to its two cases. Levy and Veanes remark, without giving the proof, that the corollary remains true over a signature consisting of a single constant and a single function symbol of arity greater than one, by encoding techniques of Farmer. Signatures are assumed to contain a constant (Section 2), and some function symbol of arity at least two is needed: second-order unification over unary function symbols only (monadic second-order unification) is decidable (Section 7, item 3).

Case (a) of Corollary 16, with a single second-order variable and first-order variables allowed, is [simple second-order unification with one second-order variable](simple-unification-with-one-function-variable.md). Without the conditions on arguments, one second-order variable occurring at most twice already gives undecidability when first-order variables may occur ([Ganzinger, Jacquemard and Veanes](second-order-unification-with-one-function.md)), and so does, modulo associativity, one second-order variable without first-order variables ([Cerna and Parsert](associative-second-order-ground-unification-is.md)).

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- Levy and Veanes, Theorem 14 and Corollary 15: a machine-acceptance encoding followed by a fixed universal-machine instance. Section 4 supplies the prescribed variable and occurrence transformations. A bare undecidable machine predicate does not give this bounded equation family.
- [Some multi-stack machine has an undecidable halting set](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [List form of unifiers of the reachability equation](rewrite-equation-unifier-normal-form.md)
- [One second-order equation for a rigid reachability constraint](second-order-equation-encoding-a-rigid-constraint.md)
- [Term encoding of a sequence of machine moves](machine-move-train-encoding.md)
- [The two equations of the machine-acceptance encoding](machine-acceptance-equation-pair.md)
- [The shared function variable uses only the word and train constructors](machine-unifier-signature-restriction.md)

## Expansion

The proof is a direct reduction from machine acceptance, independent of Goldfarb's theorem. The [unifier normal form](rewrite-equation-unifier-normal-form.md) and the [rigid-reachability equation](second-order-equation-encoding-a-rigid-constraint.md) supply the Section 3 tools. The [move-train encoding](machine-move-train-encoding.md), [two machine equations](machine-acceptance-equation-pair.md), and [signature restriction on the shared unifier](machine-unifier-signature-restriction.md) give the Section 6 construction and its syntactic restriction.

The remaining steps are:

1. Establish Lemma 12: for the fixed deterministic machine, use regularity of its encoded moves and the Train Lemma to obtain a finite ground rewrite system that rewrites exactly the move-trains among ground terms over the move signature to the empty-train constant.
2. Establish both directions of Theorem 14 for a machine that erases its tape before accepting. With $t=\ulcorner q_0v_0\urcorner$, a joint unifier must yield a move-train whose shifted projections start at the initial configuration on $v_0$, join each successor to the next configuration, and end at the final state followed by the empty string. Conversely, an accepting computation must produce a joint unifier; this uses the choices of word tails that account for length changes, including the initial and final cases.
3. Supply one fixed machine of this form with an undecidable acceptance language and the effective input encoding for the universal-machine specialization. Derive Corollary 15: a fixed two-equation system with ground argument tuples of depth at most $2$ has undecidable solvability when its individual parameter is replaced by an arbitrary ground term. The existing undecidable halting-set result alone does not give this specialization.
4. Deduce the restrictions of Corollary 16(b) from that fixed system. The paper refers to Section 4 in passing to Corollary 16; for case (b), ground substitution for the individual parameter already leaves three occurrences of $F$, two of $G$, and no individual variables. The parameter is outside the function-variable argument tuples, so the groundness and depth bounds on those tuples are unchanged. Choose one integer $n$ strictly larger than both fixed arities and the maximum argument depth.

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: Section 2 (signatures with at least one constant; simple equations), Section 6 with Theorem 14, Corollary 15, Corollary 16 and the remark after it, and Section 7, items 3 and 10.
