# Null spheres for additive Haar measures

Let $E$ be a finite-dimensional real normed space with its Borel $\sigma$-algebra. Let $\mu$ be an additive Haar measure on $E$: it is translation invariant, finite on compact sets and positive on nonempty open sets. For every $x\in E$ and every nonzero real $r$,

$$
\mu\bigl(\{y\in E:\|y-x\|=r\}\bigr)=0.
$$

The sphere is empty for $r<0$. For $r\ne 0$ the dimension may be zero. If $E$ is nontrivial, the conclusion also holds at $r=0$, where the sphere is the singleton $\{x\}$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [additive Haar measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Measure.lean#L773-L775), [ambient hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L228-L229), [`MeasureTheory.Measure.addHaar_sphere_of_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L519-L525) and, for a nontrivial space and every radius, [`MeasureTheory.Measure.addHaar_sphere`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L527-L530).
