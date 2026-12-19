# Continuous functions agree on open sets from almost-everywhere equality

Let $X$ be a topological space with a $\sigma$-algebra and a measure $\mu$ for which every nonempty open set has positive outer measure. Let $Y$ be Hausdorff, $U\subseteq X$ open and $f,g:X\to Y$ continuous on $U$. If $f=g$ almost everywhere for the restriction of $\mu$ to $U$, then $f(x)=g(x)$ for every $x\in U$.

The $\sigma$-algebra on $X$ need not contain all open sets. Neither function has to be continuous outside $U$.

## Sources

- Mathlib, [`MeasureTheory.Measure.eqOn_open_of_ae_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L112-L125), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
