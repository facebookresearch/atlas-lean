# A world forcing $\psi_T$ but not $\exists x\,(D(x) \to \bot)$ closes squares of successors

Let $T$ be a finite set of tile types, listed as on the page of its [formulas $\psi_T$ and $\varphi_T$](tiling-formula-of-a-set-of-tile-types.md). Let $(W, \leq, \{\mathcal{A}_w\}_{w \in W})$ be a [Kripke model for intuitionistic first-order logic](../../kripke-models-for-iqc.md), and let $w \in W$ be a world with

$$
w \Vdash \psi_T \qquad \text{and} \qquad w \nVdash \exists x\, \big( D(x) \to \bot \big).
$$

Write $\delta(w)$ for the domain of $\mathcal{A}_w$, and $\mathit{succ}_H^w$ and $\mathit{succ}_V^w$ for the relations of $\mathcal{A}_w$ that interpret $\mathit{succ}_H$ and $\mathit{succ}_V$. Then for all $a, b, c \in \delta(w)$ with $\mathit{succ}_H^w(a, b)$ and $\mathit{succ}_V^w(a, c)$ there is $d \in \delta(w)$ with $\mathit{succ}_H^w(c, d)$ and $\mathit{succ}_V^w(b, d)$.

## Remarks

The source states, in the proof of Theorem 1: "Suppose first that $\varphi_T \notin \mathbf{QInt(2)}$, that is, there exist a first-order intuitionistic Kripke model $\mathfrak{M} = ((W, \leq), \Delta, \delta, I)$ and some $w \in W$ such that $(\mathfrak{M}, w) \models \psi_T$ and $(\mathfrak{M}, w) \not\models \exists x\, (D(x) \to \bot)$. (7) We prove that $I(w)$ satisfies the following property: $\forall a, b, c \in \delta(w)\ \big(\mathit{succ}^w_H(a, b) \wedge \mathit{succ}^w_V(a, c) \to \exists d \in \delta(w)\, (\mathit{succ}^w_H(c, d) \wedge \mathit{succ}^w_V(b, d)\big)$. (8)" (p. 4), and proves it: "Indeed, let $a, b, c \in \delta(w)$ be such that $\mathit{succ}^w_H(a, b)$ and $\mathit{succ}^w_V(a, c)$. By (4), there is $d \in \delta(w)$ such that $\mathit{succ}^w_H(c, d)$. We show that $\mathit{succ}^w_V(b, d)$ holds as well. To this end, observe that, by (7), there is $u \geq w$ with $D^u(d)$. As the truth of predicates is preserved along the accessibility relation, we have $\mathit{succ}^u_H(a, b)$, $\mathit{succ}^u_V(a, c)$ and $\mathit{succ}^u_H(c, d)$. So, by (6), we obtain $\mathit{succ}^u_V(b, d)$. Finally, $\mathit{succ}^w_V(b, d)$ follows by (5)." (p. 4). The page reads the source's model at $w$, restricted to $\delta(w)$, as the structure $\mathcal{A}_w$ of the linked page.

## Depends on

- [The formulas $\psi_T$ and $\varphi_T$ of a finite set of tile types](tiling-formula-of-a-set-of-tile-types.md)
- [Kripke models for intuitionistic first-order logic](../../kripke-models-for-iqc.md)

## Proof depends on

None.

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, proof of Theorem 1, p. 4 (conditions (7) and (8) and the proof of (8)).
