# Clocks that reset when they reach one

In a *1-resetting* timed automaton, let $v$ be the current valuation of its clocks and let $\tau\in\mathbb Q_{\geq0}$ be the delay before an input letter. The guard of a transition is tested at the valuation

$$
 u(x)=\operatorname{frac}(v(x)+\tau),\qquad \operatorname{frac}(r)=r-\lfloor r\rfloor.
$$

If the guard holds, the next valuation is $u$ with the clocks in the transition's reset set replaced by zero. Thus a clock returns to zero whenever it reaches one, even in the absence of an input letter. This is not permission to take an arbitrary silent transition. An input transition can still reset the clock in the ordinary way.

A 1-resetting one-clock *reachability specification* accepts an infinite word if a finite prefix has a run reaching an accepting location. A 1-resetting Monitor *controller* instead uses deterministic transitions with outputs; its finite set of clocks is not restricted to one. The automatic reset applies to the clocks of that controller as well.

## Depends on

- [One-clock automata on rational timed words](rational-one-clock-specifications.md)
- [Controllers in Timer–Monitor games](timer-monitor-controllers.md)

## Proof depends on

None.

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §2 (reachability), §6, p. 64:13 (“1-resetting NTA₁”), and the controller in the forward direction of Theorem 15, p. 64:17.
