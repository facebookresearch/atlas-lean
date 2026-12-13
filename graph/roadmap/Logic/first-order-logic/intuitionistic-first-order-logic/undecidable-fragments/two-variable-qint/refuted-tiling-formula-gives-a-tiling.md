# If $\varphi_T$ is not in $\mathbf{QInt}(2)$, then $T$ tiles $\mathbb{N} \times \mathbb{N}$

Let $T$ be a finite set of tile types, listed as on the page of its [formula $\varphi_T$](tiling-formula-of-a-set-of-tile-types.md). If $\varphi_T \notin \mathbf{QInt}(2)$, the [two-variable fragment](two-variable-fragment-qint-2.md) of $\mathbf{QInt}$, then $T$ tiles $\mathbb{N} \times \mathbb{N}$: there is a map $\tau : \mathbb{N} \times \mathbb{N} \to T$ such that

$$
\mathit{up}(\tau(i, j)) = \mathit{down}(\tau(i, j + 1)), \qquad \mathit{right}(\tau(i, j)) = \mathit{left}(\tau(i + 1, j))
$$

for all $i, j \in \mathbb{N}$, that is, the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $T$ with the matching relations $H = \{(s, t) \in T \times T : \mathit{right}(s) = \mathit{left}(t)\}$ and $V = \{(s, t) \in T \times T : \mathit{up}(s) = \mathit{down}(t)\}$ has a solution.

## Remarks

The source states: "We claim that $\varphi_T \notin \mathbf{QInt(2)}$ iff $T$ tiles $\mathbb{N} \times \mathbb{N}$." (p. 4), where $T$ tiles $\mathbb{N} \times \mathbb{N}$ "in the sense that there exists a function (called a *tiling*) $\tau$ from $\mathbb{N} \times \mathbb{N}$ to $T$ such that, for all $i, j \in \mathbb{N}$, $\mathit{up}(\tau(i, j)) = \mathit{down}(\tau(i, j + 1))$ and $\mathit{right}(\tau(i, j)) = \mathit{left}(\tau(i + 1, j))$." (p. 3). Its proof of the direction stated here begins with condition (7) and property (8) at a world $w$ (p. 4) and ends: "Now, by (4) and (8), there exist $a_{i,j} \in \delta(w)$ ($i, j \in \mathbb{N}$) such that $\mathit{succ}^w_H(a_{i,j}, a_{i+1,j})$ and $\mathit{succ}^w_V(a_{i,j}, a_{i,j+1})$ hold for all $i, j \in \mathbb{N}$. So, by (1)–(3), the function $\tau$ defined by taking $\tau(i, j) = t$ iff $P^w_t(a_{i,j})$ is a tiling of $\mathbb{N} \times \mathbb{N}$." (p. 4).

## Depends on

- [The formulas $\psi_T$ and $\varphi_T$ of a finite set of tile types](tiling-formula-of-a-set-of-tile-types.md)
- [The two-variable fragment $\mathbf{QInt}(2)$](two-variable-fragment-qint-2.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

- [A world forcing $\psi_T$ but not $\exists x\,(D(x) \to \bot)$ closes squares of successors](psi-t-worlds-close-squares-of-successors.md)

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, proof of Theorem 1, pp. 3–4 (tilings of $\mathbb{N} \times \mathbb{N}$, the claim, and the proof of its first direction).
