# Fair LTL satisfaction reduces to ordinary LTL implication

Let $T$ be a state-labelled transition system without terminal states, $A$ an [LTL fairness assumption](fair-satisfaction.md), and $\varphi$ an LTL formula. Universal satisfaction over fair initial paths is equivalent to ordinary [satisfaction by all initial runs](../../model-checking-for-linear-temporal-logic/models.md) of the [implication](../../../linear-temporal-logic/imp.md) $A\Rightarrow\varphi$, that is, of $\neg A\vee\varphi$, both read under the valuation that makes an atom true at a state exactly when the state's label contains it:

$$
T\models_A\varphi\quad\Longleftrightarrow\quad T\models(A\Rightarrow\varphi).
$$

No realizability hypothesis is needed: if no fair initial path exists, both sides hold vacuously, as they do for the assumption $\mathbf G\mathbf F\,\mathit{false}$, under which no path is fair.

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, Remark 5.44 (reduction to ordinary LTL model checking).
- J.-P. Katoen, [*Model Checking*, Lecture 14: Fairness](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf), RWTH Aachen, 2019, slide 24, “Fair LTL Model Checking”.
