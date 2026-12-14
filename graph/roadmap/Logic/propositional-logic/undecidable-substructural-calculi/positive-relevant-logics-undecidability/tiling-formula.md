# The positive tiling formula of a finite set of Wang tiles

To every finite set of Wang tiles is assigned a formula in $\wedge$, $\vee$ and $\to$, built from one letter for each tile, four letters for the parities of the two coordinates of a grid point, two letters for unit steps in the two directions and a letter used as "verum".

Let $\mathcal W \subseteq \mathbb N^4$ be a finite set of [Wang tiles](wang-tilings-of-regions.md) $t = (t_W, t_E, t_N, t_S)$. The formulas are those of the language $\mathcal L$ of [positive relevant logic](../positive-relevant-logics-and-routley-meyer-frames.md), built from the propositional letters $p_0, p_1, p_2, \dots$ by $\wedge$, $\vee$ and $\to$, where $\wedge$ and $\vee$ bind more tightly than $\to$.

**Letters.** $\mathtt x = p_0$, $\mathtt y = p_1$, $\mathtt p_\top = p_2$, $\mathtt m_{0,0} = p_3$, $\mathtt m_{0,1} = p_4$, $\mathtt m_{1,0} = p_5$ and $\mathtt m_{1,1} = p_6$; if $t_1, \dots, t_k$ are the tiles of $\mathcal W$ in the lexicographic order of $\mathbb N^4$, the letter of the tile $t_l$ is $\mathtt t_l = p_{6 + l}$. For a tile $t \in \mathcal W$, $\mathtt t$ denotes its letter.

**Conventions.** A finite conjunction or disjunction is taken in increasing order of its index (tiles in the lexicographic order of $\mathbb N^4$, pairs $(i, j) \in \{0, 1\}^2$ in lexicographic order, and an index made of two of these, such as $(t, (i, j))$, $((i, j), (i', j'))$ or $(t, t')$, lexicographically) and bracketed to the right. A conjunction over an empty index set is left out of the conjunction that contains it, and a disjunction over an empty index set is the formula $\mathtt m_{0,0} \wedge \mathtt m_{0,1}$.

**Neighbours.** For $t \in \mathcal W$, the formulas of the tiles that may lie to the right of $t$ and above $t$ are

$$
\mathtt R(t) = \bigvee_{t' \in \mathcal W,\ t_E = t'_W} \mathtt t', \qquad \mathtt U(t) = \bigvee_{t' \in \mathcal W,\ t_N = t'_S} \mathtt t'.
$$

**Abbreviations.** For $i, j \in \{0, 1\}$,

$$
\mathtt G_{i,j} = \mathtt m_{i,j} \wedge \bigvee_{t \in \mathcal W} \big[\mathtt t \wedge [\mathtt y \to (\mathtt m_{i,j} \vee (\mathtt m_{i,1-j} \wedge \mathtt U(t)))]\big],
$$

$$
\begin{aligned}
\mathtt x' = {} & \mathtt x \wedge \mathtt p_\top \wedge (\mathtt p_\top \to \mathtt p_\top) \wedge \bigwedge_{t \in \mathcal W,\ i, j \in \{0, 1\}} \big[(\mathtt m_{i,j} \wedge \mathtt t) \to (\mathtt m_{i,j} \vee (\mathtt m_{1-i,j} \wedge \mathtt R(t)))\big] \\
& \wedge \bigwedge_{(i, j) \neq (i', j')} \big[(\mathtt m_{i,j} \wedge \mathtt m_{i',j'}) \to (\mathtt m_{0,0} \wedge \mathtt m_{0,1})\big] \wedge \bigwedge_{t, t' \in \mathcal W,\ t \neq t'} \big[(\mathtt t \wedge \mathtt t') \to (\mathtt m_{0,0} \wedge \mathtt m_{0,1})\big],
\end{aligned}
$$

where $(i, j)$ and $(i', j')$ range over $\{0, 1\}^2$, and

$$
\mathtt y' = \mathtt y \wedge \mathtt p_\top \wedge (\mathtt p_\top \to \mathtt p_\top), \qquad \mathtt m^{\mathtt c}_{i,j} = \mathtt m_{i,1-j} \vee \mathtt m_{1-i,j} \vee \mathtt m_{1-i,1-j},
$$

$$
\alpha = \bigwedge_{i, j \in \{0, 1\}} \big(\mathtt m^{\mathtt c}_{i,j} \to \mathtt m^{\mathtt c}_{i,j}\big), \qquad \beta_1 = \bigwedge_{i \in \{0, 1\}} \big[(\mathtt y' \to \mathtt m^{\mathtt c}_{i,i}) \to \mathtt m^{\mathtt c}_{i,1-i}\big],
$$

$$
\beta_2 = \bigwedge_{i \in \{0, 1\}} \big[(\mathtt x' \to \mathtt m^{\mathtt c}_{1-i,i}) \to \mathtt m^{\mathtt c}_{i,i}\big], \qquad \gamma = \mathtt p_\top \to \bigvee_{i, j \in \{0, 1\}} \mathtt G_{i,j}.
$$

**The tiling formula** of $\mathcal W$ is

$$
\psi_{\mathcal W} = (\alpha \wedge \beta_1 \wedge \beta_2 \wedge \gamma \wedge \mathtt G_{0,0}) \to (\mathtt x' \to \mathtt m^{\mathtt c}_{1,0}).
$$

The page fixes the letters and the conventions above, which the source leaves open; the source does not say what a disjunction over an empty index set is, as $\mathtt R(t)$ is when no tile of $\mathcal W$ may lie to the right of $t$, and the page takes it to be $\mathtt m_{0,0} \wedge \mathtt m_{0,1}$.

## Remarks

The source defines: "Let a finite tile set $\mathcal W$ be given. For each tile $t \in \mathcal W$, we introduce a propositional letter $\mathtt t$, and define formulas for the permissible rightwards and upwards neighbours, respectively, $\mathtt R(t) := \bigvee_{t' \in \mathcal W,\, t_E = t'_W} \mathtt t'$, $\mathtt U(t) := \bigvee_{t' \in \mathcal W,\, t_N = t'_S} \mathtt t'$. We further include the propositional letters $\mathtt x$, $\mathtt y$, $\mathtt p_\top$, and for each of the four combinations $i, j \in \{0, 1\}$, the letter $\mathtt m_{i,j}$." (Definition 4.1, p. 13), gives the abbreviations displayed above with "$\mathtt m^{\mathtt c}_{i,j} := \mathtt m_{i,1-j} \vee \mathtt m_{1-i,j} \vee \mathtt m_{1-i,1-j}$ (a notational complement)" (p. 13), and ends: "Finally, we let $\psi_{\mathcal W} := (\alpha \wedge \beta_1 \wedge \beta_2 \wedge \gamma \wedge \mathtt G_{0,0}) \to (\mathtt x' \to \mathtt m^{\mathtt c}_{1,0})$." (p. 13). Its binding convention is "We follow the convention that $\wedge, \vee$ bind tighter than $\to$." (Definition 2.1, p. 3). Of $\mathtt x'$ it states: "Its second and third conjuncts, $\mathtt p_\top \wedge (\mathtt p_\top \to \mathtt p_\top)$, propagate the satisfaction of $\mathtt p_\top$, while its fifth and sixth conjuncts ensure that octant points have a unique parity [i.e., satisfy at most one $\mathtt m_{i,j}$] and are assigned a unique tile [i.e., satisfy at most one $\mathtt t$]." (p. 14). The page adds the choice of distinct letters and the conventions on order, bracketing and empty index sets.

## Depends on

- [Tilings of a region of the plane by a finite set of Wang tiles](wang-tilings-of-regions.md)
- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.1, Definition 2.1, p. 3; Section 4, Definition 4.1, p. 13, and the paragraph on $\mathtt x'$ after it, p. 14. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
