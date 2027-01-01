# Epistemic formula for the local checkerboard structure

Fix the square agent $s$ and the edge agent $e$, and the labels $\Lambda = \{u, d, \ell, r, \heartsuit, \clubsuit, \diamondsuit, \spadesuit\}$: four direction atoms and four centre suits, all distinct atoms. Write $\hat K_a\varphi$ for $\neg K_a\neg\varphi$. The *local checkerboard formula* is the epistemic formula

$$
\mathrm{local} = \mathrm{oneLabel} \wedge \mathrm{oneSuit} \wedge \mathrm{edge} \wedge \mathrm{adj}.
$$

**Labels and squares.**

$$
\begin{aligned}
\mathrm{oneLabel} &= K_sK_eK_s \bigvee_{\lambda \in \Lambda}\Bigl(\lambda \wedge \bigwedge_{\mu \in \Lambda\setminus\{\lambda\}} \neg\mu\Bigr),\\
\mathrm{sq}(X) &= K_s(u \vee d \vee \ell \vee r \vee X) \wedge \hat K_s u \wedge \hat K_s d \wedge \hat K_s \ell \wedge \hat K_s r \wedge \hat K_s X,\\
\mathrm{oneSuit} &= K_sK_e\bigl(\mathrm{sq}(\heartsuit) \vee \mathrm{sq}(\clubsuit) \vee \mathrm{sq}(\diamondsuit) \vee \mathrm{sq}(\spadesuit)\bigr).
\end{aligned}
$$

**Edges.** $\mathrm{edge} = K_sK_eK_s(E_1 \vee E_2 \vee E_3)$, with

$$
\begin{aligned}
E_1 &= K_e(\ell \vee r) \wedge (r \to \hat K_e \ell) \wedge \bigl(\hat K_e r \to K_e(\ell \to K_s(u \to K_eK_s(\ell \to \hat K_e r)))\bigr),\\
E_2 &= K_e(u \vee d) \wedge (u \to \hat K_e d) \wedge \bigl(\hat K_e u \to K_e(d \to K_s(r \to K_eK_s(d \to \hat K_e u)))\bigr),\\
E_3 &= K_e(\heartsuit \vee \clubsuit \vee \diamondsuit \vee \spadesuit) \wedge \hat K_e\heartsuit \wedge \hat K_e\clubsuit \wedge \hat K_e\diamondsuit \wedge \hat K_e\spadesuit.
\end{aligned}
$$

**Adjacent suits.** For a suit $X$ with right-hand neighbour suit $Y$ and upper neighbour suit $Z$, let

$$
\mathrm{adj}(X, Y, Z) = K_sK_e\Bigl(X \to K_s\bigl((r \to K_e(\ell \to \hat K_s Y)) \wedge (u \to K_e(d \to \hat K_s Z))\bigr)\Bigr),
$$

and let $\mathrm{adj}$ be the conjunction of $\mathrm{adj}(\heartsuit, \clubsuit, \spadesuit)$, $\mathrm{adj}(\clubsuit, \heartsuit, \diamondsuit)$, $\mathrm{adj}(\diamondsuit, \spadesuit, \clubsuit)$ and $\mathrm{adj}(\spadesuit, \diamondsuit, \heartsuit)$.

## Depends on

- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)

## Remarks

The formula is read in models where each square is a square-agent class with one world per direction and a centre carrying one suit. The edge agent cannot distinguish facing sides of adjacent squares, nor any two centres. The suits form the checkerboard pattern of the source's Figure 3:
- $\heartsuit$ and $\clubsuit$ alternate along even rows;
- $\spadesuit$ and $\diamondsuit$ alternate along odd rows.

In $E_1$ and $E_2$ the conditional is read inside the conjunction, as the source's explanation of the formula requires: a left-side world that sees a right side through the edge agent lies in a square whose upper neighbour also has a left neighbour.

The conjuncts $r \to \hat K_e \ell$ and $u \to \hat K_e d$ make every right side face a left side and every upper side face a lower side, so that every square has a right-hand and an upper neighbour. The last clauses speak only of left sides, by $\ell \to \hat K_e r$, and of lower sides, by $d \to \hat K_e u$, because a centre sees no direction through the edge agent.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §5, equations (5)–(14) and the explanations after each, pp. 18–20, with Figures 3 and 4, pp. 16–17.
