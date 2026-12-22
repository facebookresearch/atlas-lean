# The Borel measure induced by a monotone right-continuous function

Let $X$ be a densely linearly ordered space with its order topology and Borel sigma-algebra. Assume the topology has a countable base and every closed bounded interval is compact. A nondecreasing right-continuous function $f:X\to\mathbb R$ induces a Borel measure: it gives $(a,b]$ the mass $\max(f(b)-f(a),0)$, viewed in the extended nonnegative reals, and gives a least element zero mass if one exists. When $b\le a$ the interval is empty and its mass is zero. A constant function induces the zero measure.

Source: Mathlib, [`StieltjesFunction.measure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Stieltjes.lean#L520 "StieltjesFunction.measure").
