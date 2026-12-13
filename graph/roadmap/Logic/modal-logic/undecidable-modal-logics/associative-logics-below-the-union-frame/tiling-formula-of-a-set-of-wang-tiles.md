# The tiling formula of a finite set of Wang tiles

Let $\mathcal W$ be a finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), each a $4$-tuple $t = (t_u, t_d, t_l, t_r)$ of natural numbers, the colours of its up, down, left and right edges, given with a listing $t_1, \dots, t_k$ of its distinct elements ($k \ge 0$). For $t \in \mathcal W$, the tiles that match $t$ to the right and upward are

$$
R(t) = \{t' \in \mathcal W : t_r = t'_l\}, \qquad U(t) = \{t' \in \mathcal W : t_u = t'_d\}.
$$

The formulas are those of the language $\mathcal L$ of [associative normal modal logic](../associative-normal-modal-logic.md), the [formulas](../formula-2.md) built from the propositional variables $p_0, p_1, \dots$ by $\bot$, $\neg$, $\vee$ and the [binary diamond](../binary-diamond.md) $\circ$. Write $\top = \neg\bot$, $\varphi \wedge \psi = \neg(\neg\varphi \vee \neg\psi)$ and $\varphi \to \psi = \neg\varphi \vee \psi$, and let $\varphi \hookrightarrow \psi$, $\psi \hookleftarrow \varphi$ and $\Box\varphi$ be the [hooked arrows and the box](hooked-arrows-and-box.md) of formulas $\varphi$ and $\psi$.

The letters are $x_e = p_0$, $x_o = p_1$, $y_e = p_2$, $y_o = p_3$, $x' = p_4$, $y' = p_5$, and $q_{t_i} = p_{5+i}$ for $1 \le i \le k$. For $t \in \mathcal W$ put

$$
\theta_t = q_t \wedge \bigwedge_{t' \in \mathcal W,\ t' \ne t} \neg q_{t'}, \qquad \rho_t = \bigvee_{t' \in R(t)} \theta_{t'}, \qquad \upsilon_t = \bigvee_{t' \in U(t)} \theta_{t'}.
$$

A conjunction or disjunction over tiles follows the listing, one over pairs $(a, b) \in \{e, o\}^2$ follows the order $(e, e), (e, o), (o, e), (o, o)$, and one over written formulas follows the order written; each is bracketed to the right, an empty conjunction is $\top$ and an empty disjunction is $\bot$. The diamond $\circ$ binds more tightly than $\wedge$, $\vee$ and $\to$. Write $\bar e = o$ and $\bar o = e$, and number the pairs $(a_1, b_1) = (e, e)$, $(a_2, b_2) = (e, o)$, $(a_3, b_3) = (o, e)$ and $(a_4, b_4) = (o, o)$. Let

$$
\alpha_1 = \Box(x_e \to [x' \circ x_o]), \qquad \alpha_2 = \Box(x_o \to [x' \circ x_e]), \qquad \alpha_3 = \Box(y_e \to [y_o \circ y']), \qquad \alpha_4 = \Box(y_o \to [y_e \circ y']),
$$

$$
\beta_1 = \Box\Big(\Big[\bigvee_{a, b \in \{e, o\}} x_a \circ y_b\Big] \to \bigvee_{t \in \mathcal W} \theta_t\Big), \qquad \beta_2 = \Box \bigwedge_{a, b \in \{e, o\}} \Big(x_a \circ y_b \to \bigwedge_{(a', b') \ne (a, b)} \neg(x_{a'} \circ y_{b'})\Big),
$$

and, for $i \in \{1, 2, 3, 4\}$ with $(a, b) = (a_i, b_i)$,

$$
\gamma^h_i = \Box \bigwedge_{t \in \mathcal W} \Big([x_a \circ y_b \wedge \theta_t] \to \big[x' \hookrightarrow (x_a \circ y_b \vee [x_{\bar a} \circ y_b \wedge \rho_t])\big]\Big),
$$

$$
\gamma^v_i = \Box \bigwedge_{t \in \mathcal W} \Big([x_a \circ y_b \wedge \theta_t] \to \big[(x_a \circ y_b \vee [x_a \circ y_{\bar b} \wedge \upsilon_t]) \hookleftarrow y'\big]\Big).
$$

The *tiling formula* of $\mathcal W$ is

$$
\varphi_{\mathcal W} = \neg\big(x_e \circ y_e \wedge \alpha_1 \wedge \alpha_2 \wedge \alpha_3 \wedge \alpha_4 \wedge \beta_1 \wedge \beta_2 \wedge (\gamma^h_1 \wedge \gamma^v_1) \wedge (\gamma^h_2 \wedge \gamma^v_2) \wedge (\gamma^h_3 \wedge \gamma^v_3) \wedge (\gamma^h_4 \wedge \gamma^v_4)\big).
$$

## Remarks

The source defines tiles: "A (Wang) tile is a 4-tuple $t = (t_u, t_d, t_l, t_r) \in \omega^4$, representing a unit square with edge colours: $t_u$ (up), $t_d$ (down), $t_l$ (left), and $t_r$ (right)." (Definition 3.1, p. 7). Its Definition 4.3 reads: "Given a tile $t \in \mathcal W$, denote the sets of tiles that match to the right and upward, respectively, by $R(t) = \{t' \in \mathcal W \mid t_r = t'_l\}$ and $U(t) = \{t' \in \mathcal W \mid t_u = t'_d\}$. For each tile $t \in \mathcal W$, we introduce a propositional letter $\mathtt t$ and, by an abuse of notation, identify the tile $t \in \mathcal W$ with the conjunction of literals $t := \mathtt t \wedge \bigwedge_{t \neq t' \in \mathcal W} \neg\mathtt t'$." and "By a further abuse, we define formulas corresponding to the sets of tiles that match to the right and upward, respectively, by $\mathtt R(t) := \bigvee_{t' \in R(t)} t'$ and $\mathtt U(t) := \bigvee_{t' \in U(t)} t'$." (p. 15); it introduces the letters $\mathtt x_e$, $\mathtt x_o$, $\mathtt y_e$, $\mathtt y_o$, $\mathtt x'$ and $\mathtt y'$, displays the formulas $(\alpha_1)$ to $(\gamma^v_4)$ (pp. 15–16), and concludes "Finally, we let $\phi_{\mathcal W} := \neg\big(\mathtt x_e \circ \mathtt y_e \wedge \bigwedge \alpha_i \wedge \bigwedge \beta_i \wedge \bigwedge (\gamma^h_i \wedge \gamma^v_i)\big)$." (p. 16). Its language has "The connectives $\wedge, \to, \leftrightarrow$ and the constants $\bot, \top$ are defined as usual." (Definition 2.1, p. 3). The page writes $q_t$, $\theta_t$, $\rho_t$ and $\upsilon_t$ for the source's $\mathtt t$, $t$, $\mathtt R(t)$ and $\mathtt U(t)$, and writes the eight formulas $\gamma^h_i$ and $\gamma^v_i$ as one scheme. The source names the letters without fixing them; the page adds the choice of variables, the listing of $\mathcal W$, the order and bracketing of conjunctions and disjunctions, the readings of empty conjunctions and disjunctions, the precedence of $\circ$, and the readings of $\top$, $\wedge$ and $\to$ above.

## Depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Associative normal modal logic](../associative-normal-modal-logic.md)
- [Formula](../formula-2.md)
- [Binary Diamond](../binary-diamond.md)
- [The hooked arrows and the box defined from the binary diamond](hooked-arrows-and-box.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2.1, p. 3; Section 3, Definition 3.1, p. 7; Section 4, Definition 4.3, pp. 15–16.
