# Multiplicative shear preserves a product measure

Let $G$ be a group with a σ-algebra such that multiplication $G\times G\to G$ is measurable for the product σ-algebra. Let $\mu$ and $\nu$ be s-finite measures on $G$, meaning that each is a countable sum of finite measures. Suppose that $\nu$ is invariant under every left translation $y\mapsto xy$ for $x\in G$.

Then the shear $S:G\times G\to G\times G$ given by $S(x,y)=(x,xy)$ is measurable and

$$
S_*(\mu\otimes\nu)=\mu\otimes\nu.
$$

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`MeasureTheory.measurePreserving_prod_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Prod.lean#L55-L86).
- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`SFinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L32-L34) and [`MeasurePreserving`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean#L44-L47).
