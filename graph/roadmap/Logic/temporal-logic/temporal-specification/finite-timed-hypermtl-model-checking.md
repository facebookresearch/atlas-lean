# Model checking a finite timed automaton against HyperMTL

Fix a finite set $AP$ of atomic propositions and let $\Sigma=2^{AP}$. A trace over $\Sigma$ is a finite sequence of labelled events $(\sigma_1,\tau_1),\ldots,(\sigma_n,\tau_n)$ with strictly increasing timestamps in $\mathbb R_{\ge0}$. The first timestamp may be zero. Let $\mathcal A$ be a finite timed automaton over $\Sigma$ with an initial location, final locations, real-valued clocks initially at zero, conjunctions of clock comparisons $x<c$, $x\le c$, $x>c$ or $x\ge c$ for $c\in\mathbb N$, and clock resets. Its language $L(\mathcal A)$ consists of the traces with some run ending in a final location.

A HyperMTL formula has a prenex sequence of existential or universal trace quantifiers, followed by a matrix built from $\top$, $\top_\pi$, $p_\pi$ for $p\in AP$, conjunction, negation, and interval-constrained until and since. Each quantifier binds a fresh trace variable; a formula is closed if every trace-variable occurrence is bound. The intervals are non-singular with endpoints in $\mathbb N\cup\{\infty\}$.

**Definition.** For a mode $s\in\{\mathrm{async},\mathrm{sync}\}$, an automaton $\mathcal A$ and a closed formula $\phi$, the model-checking judgment holds exactly when

$$
 (L(\mathcal A),0)\models^{\varnothing}_s\phi .
$$

Here $\varnothing$ is the empty trace assignment. At a quantifier the assignment is extended by assigning its variable one trace of $L(\mathcal A)$: at least one choice must satisfy the body for $\exists$, and every choice must satisfy it for $\forall$. In asynchronous mode every trace in the language is eligible. In synchronous mode its set of event timestamps must equal that of every trace already assigned; the first quantifier is unrestricted. Equality of timestamps does not require equal event labels.

The matrix uses the source's pointwise semantics. At time $t$, $\top$ requires an event on some assigned trace, $\top_\pi$ requires an event on trace $\pi$, and $p_\pi$ requires such an event whose label contains $p$. A negated atomic proposition likewise tests an event of the named trace, with $p$ absent from its label. The negation $\bot_\pi$ of $\top_\pi$ holds at $t$ exactly when trace $\pi$ has no event at $t$, and the negation $\bot$ of $\top$ exactly when no assigned trace has one. For $\psi_1\,\mathsf U_I\,\psi_2$, some later event time $t'>t$ of an assigned trace, with $t'-t\in I$, must satisfy $\psi_2$, and every intervening event time must satisfy $\psi_1$. Since uses earlier event times instead. General negation is interpreted using negation normal form and the dual operators of §2, not by treating a missing event as a negative literal.

## Remarks

The decision problem takes the automaton and the formula as input, with the mode fixed. Satisfiability asks a different question: does **some nonempty** trace set satisfy the formula? The model-checking judgment instead tests the particular language $L(\mathcal A)$, which can be empty.

## Depends on

- [Timed automata over finite timed words](../../../TheoryOfComputation/automata-and-formal-languages/omega-automata-and-timed-models/timed-automata/decision-problems-for-timed-languages/timed-automata-over-finite-timed-words.md) (final-state acceptance; here the source permits a zero first timestamp and uses the guards specified above)

## Proof depends on

None.

## Expansion

A formalization needs the finite-word pointwise matrix-satisfaction clauses, including dual temporal operators in negation normal form, under the event conventions of §2. The infinite, time-divergent word convention is not a substitute.

## Sources

- H.-M. Ho, R. Zhou and T. M. Jones, [*On Verifying Timed Hyperproperties*](https://doi.org/10.4230/LIPIcs.TIME.2019.20), TIME 2019, LIPIcs 147, article 20, §2, timed words (p. 20:4), timed automata and MTL (pp. 20:5–6), trace quantifiers and pointwise asynchronous and synchronous truth (pp. 20:6–8), and the closed model-checking judgment at time zero (p. 20:8).
