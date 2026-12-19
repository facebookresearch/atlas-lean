# ω-Scott-continuous maps

Let $\alpha$ and $\beta$ be ω-complete partial orders: partial orders in which every chain $c_0 \le c_1 \le c_2 \le \cdots$ has a least upper bound. A map $f : \alpha \to \beta$ is *ω-Scott-continuous* if, for every chain $c$ of $\alpha$ and every least upper bound $a$ of $\{c_n : n \in \mathbb{N}\}$, the value $f(a)$ is a least upper bound of $\{f(c_n) : n \in \mathbb{N}\}$; that is, $f\big(\sup_n c_n\big) = \sup_n f(c_n)$ for every chain.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `OmegaCompletePartialOrder.ωScottContinuous` in `Mathlib.Order.OmegaCompletePartialOrder` ("A function `f` between `ω`-complete partial orders is `ωScottContinuous` if it is Scott continuous over chains") and `ScottContinuousOn` in `Mathlib.Order.ScottContinuity`.
