# Almost-everywhere properties pass to almost every section

Let $(X,\mathcal S,\mu)$ and $(Y,\mathcal T,\nu)$ be measure spaces. Assume $\nu$ is s-finite, meaning a countable sum of finite measures. If a property $P(x,y)$ holds for $(\mu\times\nu)$-almost every $(x,y)\in X\times Y$, then for $\mu$-almost every $x$ it holds for $\nu$-almost every $y$.

The exceptional sets are measured by outer measure. No measurability of the set where $P$ holds and no finiteness assumption on $\mu$ are required.

## Sources

- Mathlib, [`MeasureTheory.Measure.ae_ae_of_ae_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L440-L442), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
