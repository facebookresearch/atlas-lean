# A tiling of $\mathbb{N} \times \mathbb{N}$ gives an infinite fan refuting $\varphi_T$ at its root

Let $T$ be a finite set of tile types, listed as on the page of its [formula $\varphi_T$](tiling-formula-of-a-set-of-tile-types.md), and let $\tau : \mathbb{N} \times \mathbb{N} \to T$ be a tiling of $\mathbb{N} \times \mathbb{N}$: for all $i, j \in \mathbb{N}$,

$$
\mathit{up}(\tau(i, j)) = \mathit{down}(\tau(i, j + 1)), \qquad \mathit{right}(\tau(i, j)) = \mathit{left}(\tau(i + 1, j)),
$$

a solution of the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $T$ with $H = \{(s, t) \in T \times T : \mathit{right}(s) = \mathit{left}(t)\}$ and $V = \{(s, t) \in T \times T : \mathit{up}(s) = \mathit{down}(t)\}$. Let $\mathfrak{M}_\tau = (W, \leq, \{\mathcal{A}_w\}_{w \in W})$ be given by:

- $W = \{w_0\} \cup (\mathbb{N} \times \mathbb{N})$ for a point $w_0 \notin \mathbb{N} \times \mathbb{N}$, and $\leq$ is the reflexive closure of $\{w_0\} \times (\mathbb{N} \times \mathbb{N})$;
- every structure $\mathcal{A}_w$ has the domain $\Delta = \mathbb{N} \times \mathbb{N}$, and interprets $\mathit{succ}_H$ as $\{((i, j), (i + 1, j)) : (i, j) \in \Delta\}$, $\mathit{succ}_V$ as $\{((i, j), (i, j + 1)) : (i, j) \in \Delta\}$, $D$ as $\emptyset$ when $w = w_0$ and as $\{w\}$ when $w \neq w_0$, each $P_t$ with $t \in T$ as $\{(i, j) \in \Delta : \tau(i, j) = t\}$, and every other predicate letter as the empty relation.

Then $\mathfrak{M}_\tau$ is a [Kripke model for intuitionistic first-order logic](../../kripke-models-for-iqc.md) and an [infinite fan](infinite-fan.md), and $w_0 \nVdash \varphi_T$.

The page assumes that $w_0$ is not in $\mathbb{N} \times \mathbb{N}$ and that the predicate letters that do not occur in $\varphi_T$ are empty.

## Remarks

The source states, in the proof of Theorem 1: "Conversely, suppose that there is a tiling $\tau : \mathbb{N} \times \mathbb{N} \to T$. We define a first-order intuitionistic Kripke model $\mathfrak{M} = ((W, \leq), \Delta, \delta, I)$ refuting $\varphi_T$ as follows: $W = \{w_0\} \cup (\mathbb{N} \times \mathbb{N})$ and $\leq$ is the reflexive closure of $\{w_0\} \times (\mathbb{N} \times \mathbb{N})$, $\Delta = \mathbb{N} \times \mathbb{N}$, for every $w \in W$, $\delta(w) = \Delta$, $I(w) = (\Delta, \mathit{succ}^w_H, \mathit{succ}^w_V, D^w, P^w_t)_{t \in T}$, where $\mathit{succ}^w_H = \{((i, j), (i + 1, j)) \mid (i, j) \in \Delta\}$, $\mathit{succ}^w_V = \{((i, j), (i, j + 1)) \mid (i, j) \in \Delta\}$, $D^{w_0} = \emptyset$ and $D^w = \{w\}$ whenever $w \neq w_0$ and $P^w_t = \{(i, j) \in \Delta \mid \tau(i, j) = t\}$ for every $t \in T$. It is straightforward to check that $(\mathfrak{M}, w_0) \not\models \varphi_T$." (p. 5). It continues: "It may be worth noting that in fact we have proved a statement somewhat more general than Theorem 1." (p. 5), and then defines infinite fans by the conditions quoted on the page on [infinite fans](infinite-fan.md). The page reads the source's model as the Kripke model of the linked page whose structures have the domain $\Delta$, states that it is an infinite fan, with $V = \mathbb{N} \times \mathbb{N}$, as the source's remark uses, and adds the two assumptions above.

## Depends on

- [The formulas $\psi_T$ and $\varphi_T$ of a finite set of tile types](tiling-formula-of-a-set-of-tile-types.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Kripke models for intuitionistic first-order logic](../../kripke-models-for-iqc.md)
- [Infinite fans](infinite-fan.md)

## Proof depends on

None.

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, proof of Theorem 1 and the remark after it, p. 5 (the model refuting $\varphi_T$ and infinite fans).
