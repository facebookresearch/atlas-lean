# If $\varphi_T$ is not in $\mathbf{QInt}(2)$, then $T$ tiles $\mathbb{N} \times \mathbb{N}$

Let $T$ be a finite set of tile types, listed as on the page of its [formula $\varphi_T$](tiling-formula-of-a-set-of-tile-types.md). If $\varphi_T \notin \mathbf{QInt}(2)$, the [two-variable fragment](two-variable-fragment-qint-2.md) of $\mathbf{QInt}$, then $T$ tiles $\mathbb{N} \times \mathbb{N}$: there is a map $\tau : \mathbb{N} \times \mathbb{N} \to T$ such that

$$
\mathit{up}(\tau(i, j)) = \mathit{down}(\tau(i, j + 1)), \qquad \mathit{right}(\tau(i, j)) = \mathit{left}(\tau(i + 1, j))
$$

for all $i, j \in \mathbb{N}$, that is, the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $T$ with the matching relations $H = \{(s, t) \in T \times T : \mathit{right}(s) = \mathit{left}(t)\}$ and $V = \{(s, t) \in T \times T : \mathit{up}(s) = \mathit{down}(t)\}$ has a solution.

## Remarks

The source claims that $\varphi_T \notin \mathbf{QInt(2)}$ holds exactly when $T$ tiles $\mathbb{N} \times \mathbb{N}$ (proof of Theorem 1, p. 4); the page states the first direction, and the source's tilings are those of the statement (p. 3). Its proof of that direction uses (4) and (8), at a world $w$ satisfying (7), to find elements $a_{i,j} \in \delta(w)$ linked as a grid by $\mathit{succ}^w_H$ and $\mathit{succ}^w_V$, and reads the tiling off the letters $P_t$ that hold of them, using (1)–(3) (p. 4).

## Depends on

- [The formulas $\psi_T$ and $\varphi_T$ of a finite set of tile types](tiling-formula-of-a-set-of-tile-types.md)
- [The two-variable fragment $\mathbf{QInt}(2)$](two-variable-fragment-qint-2.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

- [A world forcing $\psi_T$ but not $\exists x\,(D(x) \to \bot)$ closes squares of successors](psi-t-worlds-close-squares-of-successors.md)

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, proof of Theorem 1, pp. 3–4 (tilings of $\mathbb{N} \times \mathbb{N}$, the claim, and the proof of its first direction).
