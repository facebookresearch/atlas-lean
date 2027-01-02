# Effective negative test for randomized non-strict window synthesis

Let $M$ be a finite labeled Markov decision process with rational transition probabilities, initial state $s_0$ and a nonempty set of enabled actions at each state. Use a finite transition table with each rational encoded by a binary numerator and a positive binary denominator, the state labels for the propositions in the formula, and finite horizons written in unary. Let $\Phi$ be a [flat non-strict window formula](closed-feasibility-sets-for-finite-global-probability-windows.md). Thus the temporal horizons are finite, the path tests contain no nested probabilities, and the state condition combines literals and non-strict integer linear probability inequalities by conjunction and disjunction.

A strategy may depend on the entire state and action history and may use arbitrary real probabilities on the enabled actions. It is correct at a history from $s_0$ if that history has probability zero or the induced chain satisfies $\Phi$ there.

There is an algorithm that, given $M$, $\Phi$ and an integer $N\ge0$, decides whether a single strategy is correct at all histories of length at most $N$. In particular $N=0$ tests the initial history, whose window may look ahead beyond depth zero.

For the global problem there is a machine that halts on exactly those pairs $(M,\Phi)$ for which **no** strategy satisfies $\forall\mathbf G\,\Phi$ at $s_0$. Equivalently, the set of pairs admitting a strategy correct at every reachable history is co-recognizable. This is not a decision procedure for the global problem.

## Depends on

- [Markov decision processes and adversaries](../markov-decision-processes-and-adversaries.md)
- [Closed feasibility sets for finite global probability windows](closed-feasibility-sets-for-finite-global-probability-windows.md): the syntax, history semantics and correctness predicate.
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Closed feasibility sets for finite global probability windows](closed-feasibility-sets-for-finite-global-probability-windows.md): infeasibility has a finite depth witness.
- [Terms of the language of ordered rings](../../../../model-theory/quantifier-elimination-for-real-closed-fields/term.md)
- [Formulas of the language of ordered rings](../../../../model-theory/quantifier-elimination-for-real-closed-fields/formula.md)
- [Quantifier elimination preserves truth](../../../../model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)
- [Quantifier elimination yields quantifier-free formulas](../../../../model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Rolle's theorem](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md)
- [The Hermite form of a monic polynomial with a weight](../../../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/counting-roots-with-hermite-forms/weighted-form.md)
- [Rank and signature count roots with a nonvanishing weight](../../../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/counting-roots-with-hermite-forms/one-condition.md)
- [Sylvester's law of inertia](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md)

## Expansion

- Build the finite ordered-ring sentence through the tested depth plus the largest horizon, using one simplex per decision history.
- Compare the compactness argument with a fixed point on portfolios of window strategies.
- Make the elimination of the strategy variables effective and extend any feasible assignment beyond the finite tree.

## Sources

- B. Bordais, D. Busatto-Gaston, S. Guha and J.-F. Raskin, *Strategy Synthesis for Global Window PCTL*, in *49th International Colloquium on Automata, Languages, and Programming (ICALP 2022)*, Leibniz International Proceedings in Informatics 229, Schloss Dagstuhl, 2022, pp. 115:1–115:20, doi:[10.4230/LIPIcs.ICALP.2022.115](https://doi.org/10.4230/LIPIcs.ICALP.2022.115); in the numbering of arXiv:2204.14107v1, Theorem 24 and Section 3 (not read; unverified), for the membership context.
- The bounded-depth decision and the negative test by finite approximations are derived here.
