# Fair LTL satisfaction reduces to ordinary LTL implication

Let $T$ be a state-labelled transition system without terminal states, $A$ an [LTL fairness assumption](fair-satisfaction.md), and $\varphi$ an LTL formula. Universal satisfaction over fair initial paths is equivalent to ordinary [satisfaction by all initial runs](../../model-checking-for-linear-temporal-logic/models.md) of the [implication](../../../linear-temporal-logic/imp.md) $A\Rightarrow\varphi$, that is, of $\neg A\vee\varphi$, both read under the valuation that makes an atom true at a state exactly when the state's label contains it:

$$
T\models_A\varphi\quad\Longleftrightarrow\quad T\models(A\Rightarrow\varphi).
$$

No realizability hypothesis is needed: if no fair initial path exists, both sides hold vacuously, as they do for the assumption $\mathbf G\mathbf F\,\mathit{false}$, under which no path is fair.

## Depends on

- [Fair initial paths and fair LTL satisfaction](fair-satisfaction.md)
- [Satisfaction by all initial runs](../../model-checking-for-linear-temporal-logic/models.md)
- [Implication in LTL](../../../linear-temporal-logic/imp.md)

## Proof depends on

- [Runs are sequences with a transition between adjacent states](../../model-checking-for-linear-temporal-logic/is-run-iff.md)
- [Run semantics of LTL is word semantics](../../../the-run-semantics-of-ltl-agrees-with-the-word-se/satisfies-iff-word-satisfies.md)

The initial runs that the right-hand side quantifies over are exactly the initial paths, and a formula holds on a path read as a run exactly when it holds on it read as an ω-word of states. Expand the implication on each initial path: on a path that is not fair it holds whatever $\varphi$ says, and on a fair path it holds exactly when $\varphi$ does.

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, Remark 5.44 (reduction to ordinary LTL model checking).
- J.-P. Katoen, [*Model Checking*, Lecture 14: Fairness](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf), RWTH Aachen, 2019, slide 24, “Fair LTL Model Checking”.
