# Continuous equality on a set contained in the closure of its interior

Let $X$ be a topological space equipped with a measurable space structure and a measure $\mu$ positive on every nonempty open set. Let $Y$ be a Hausdorff space, $s\subseteq X$, and $f,g:X\to Y$ continuous on $s$. If $f=g$ almost everywhere for $\mu$ restricted to $s$ and $s\subseteq\overline{\operatorname{int}(s)}$, then $f(x)=g(x)$ for every $x\in s$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`MeasureTheory.Measure.eqOn_of_ae_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L132-L137).
