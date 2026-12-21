# A world forcing $\psi_T$ but not $\exists x\,(D(x) \to \bot)$ closes squares of successors

Let $T$ be a finite set of tile types, listed as on the page of its [formulas $\psi_T$ and $\varphi_T$](tiling-formula-of-a-set-of-tile-types.md). Let $(W, \leq, \{\mathcal{A}_w\}_{w \in W})$ be a [Kripke model for intuitionistic first-order logic](../../kripke-models-for-iqc.md), and let $w \in W$ be a world with

$$
w \Vdash \psi_T \qquad \text{and} \qquad w \nVdash \exists x\, \big( D(x) \to \bot \big).
$$

Write $\delta(w)$ for the domain of $\mathcal{A}_w$, and $\mathit{succ}_H^w$ and $\mathit{succ}_V^w$ for the relations of $\mathcal{A}_w$ that interpret $\mathit{succ}_H$ and $\mathit{succ}_V$. Then for all $a, b, c \in \delta(w)$ with $\mathit{succ}_H^w(a, b)$ and $\mathit{succ}_V^w(a, c)$ there is $d \in \delta(w)$ with $\mathit{succ}_H^w(c, d)$ and $\mathit{succ}_V^w(b, d)$.

## Remarks

The source proves this property, its (8), for a world $w$ satisfying its condition (7), the hypothesis above, in the proof of Theorem 1 (p. 4): sentence (4) supplies $d$, and condition (7), the upward persistence of the relations and sentences (6) and (5) give $\mathit{succ}^w_V(b, d)$. The page reads the source's model at $w$, restricted to $\delta(w)$, as the structure $\mathcal{A}_w$ of the linked page.

## Depends on

- [The formulas $\psi_T$ and $\varphi_T$ of a finite set of tile types](tiling-formula-of-a-set-of-tile-types.md)
- [Kripke models for intuitionistic first-order logic](../../kripke-models-for-iqc.md)

## Proof depends on

None.

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, proof of Theorem 1, p. 4 (conditions (7) and (8) and the proof of (8)).
