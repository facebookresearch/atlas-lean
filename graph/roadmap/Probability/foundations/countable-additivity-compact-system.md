# Countable additivity by approximation from a compact system

Let $\mathcal R$ be a ring of subsets of a set $S$: it contains $\varnothing$ and is closed under binary
unions and set differences. Let $m:\mathcal P(S)\to[0,\infty]$ be zero on $\varnothing$ and finitely
additive on $\mathcal R$. Assume $m(A)<\infty$ for each $A\in\mathcal R$.

Let $\mathcal K\subseteq\mathcal R$ be a compact system: if a sequence $K_0,K_1,\ldots$ in $\mathcal K$ has
empty intersection, then $\bigcap_{j=0}^n K_j=\varnothing$ for some $n$. Suppose that for each $A\in\mathcal R$
and each $0<\varepsilon\le\infty$ there is a $K\in\mathcal K$ with $K\subseteq A$ and
$m(A\setminus K)\le\varepsilon$.

Then for every pairwise disjoint sequence $(A_n)_{n\ge 0}$ in $\mathcal R$ whose union also belongs to
$\mathcal R$,

$$
m\left(\bigcup_{n\ge 0} A_n\right)=\sum_{n\ge 0}m(A_n).
$$

## Sources

- [Mathlib, `MeasureTheory.addContent_iUnion_eq_sum_of_innerRegular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/AddContent/CompactSystem.lean#L69-L81).
- [Mathlib, `MeasureTheory.IsSetRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/SetSemiring.lean#L68-L73) and [`MeasureTheory.AddContent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/AddContent.lean#L72-L81).
- [Mathlib, `IsCompactSystem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/CompactSystem.lean#L48-L51) and [`Set.dissipate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SetDissipate.lean#L24-L26).
