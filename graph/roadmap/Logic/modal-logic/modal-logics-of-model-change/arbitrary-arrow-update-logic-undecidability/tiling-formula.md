# The arbitrary arrow update formula of a tiling instance

Let $A$ be a finite set of agents containing six distinct agents $a$, $b$, $\mathit{up}$, $\mathit{down}$, $\mathit{left}$ and $\mathit{right}$, and let $D = \{\mathit{up}, \mathit{down}, \mathit{left}, \mathit{right}\}$. Let $C$ be a finite set of colors and $\mathit{types}$ a finite set of tile types over $C$, that is, of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) given as maps $i : \{\mathit{north}, \mathit{south}, \mathit{east}, \mathit{west}\} \to C$. Take pairwise distinct propositional variables $p$, $p_i$ for $i \in \mathit{types}$, and $\mathit{north}_c$, $\mathit{south}_c$, $\mathit{east}_c$ and $\mathit{west}_c$ for $c \in C$. The formulas below are formulas of [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md) AAUL over these agents, with $\Diamond_x\varphi = \neg\Box_x\neg\varphi$, $\langle\Uparrow\rangle\varphi = \neg[\Uparrow]\neg\varphi$, the usual Boolean abbreviations, $\top$ a fixed propositional tautology and $\bot = \neg\top$, an empty conjunction read as $\top$ and an empty disjunction as $\bot$, $\bigwedge_{i \ne j \in \mathit{types}}$ ranging over the ordered pairs of distinct elements of $\mathit{types}$, and $(\varphi, B, \psi)$, for a set $B$ of agents, standing for the clauses $(\varphi, x, \psi)$ with $x \in B$. The *tiling formula* of $\mathit{types}$ is

$$
\chi_{\mathit{types}} = \psi_{\mathit{grid}} \wedge [U_{\mathit{grid}}]\psi_{\mathit{grid}} \wedge \psi_{\mathit{types}},
$$

where

- the grid formula, the grid update and the tiling conditions are

    $$
    \begin{aligned}
    \psi_{\mathit{grid}} &= \psi_1 \wedge \bigwedge_{x \in D}\bigl(\psi_{2,x} \wedge \psi_{3,x} \wedge \mathit{propd}_x \wedge \mathit{return}_x\bigr) \wedge \mathit{inverse} \wedge \mathit{commute},\\
    U_{\mathit{grid}} &= (p \to \psi_{\mathit{grid}}, a, \top), (\top, A \setminus \{a\}, \top),\\
    \psi_{\mathit{types}} &= \mathit{one\_tile} \wedge \mathit{one\_color} \wedge \mathit{tile\_colors} \wedge \mathit{tile\_match};
    \end{aligned}
    $$

- for each direction $x \in D$,

    $$
    \begin{aligned}
    \psi_1 &= \Diamond_a\top \wedge [\Uparrow](\Diamond_a\top \to \Box_b\Box_b\Diamond_a\top),\\
    \psi_{2,x} &= p \wedge \Diamond_b\top \wedge \Box_b\bigl(\neg p \wedge \Diamond_b p \wedge \Diamond_x(\neg p \wedge \Diamond_b p) \wedge \Box_x\neg p\bigr),\\
    \psi_{3,x} &= \Box_b\bigl(\mathit{ref} \wedge \Box_x\mathit{ref} \wedge [\Uparrow](\Diamond_x\Diamond_a\top \to \Box_x\Diamond_a\top)\bigr),\\
    \mathit{ref} &= \Diamond_a\top \wedge [\Uparrow]\Box_a\Diamond_a\top;
    \end{aligned}
    $$

- with $\theta_x = \Diamond_x\Diamond_a\top \wedge \Diamond_b\Diamond_b\Box_a\bot$, an abbreviation used only on this page,

    $$
    \begin{aligned}
    \mathit{propd}_x &= \Box_b[\Uparrow]\Bigl(\bigl(\Box_a\bot \wedge \Diamond_x\Diamond_a\top \wedge \Diamond_b(\Diamond_b\top \wedge \Box_b\Diamond_a\top) \wedge \langle\Uparrow\rangle\theta_x\bigr) \to [U_x]\langle\Uparrow\rangle\theta_x\Bigr),\\
    U_x &= (p \vee \Box_a\bot, b, \top), (\top, a, \top), (\Box_a\bot, x, \top),\\
    \mathit{return}_x &= \Box_b\langle\Uparrow\rangle\bigl(\Box_a\bot \wedge \Diamond_x\Diamond_a\top \wedge \Diamond_b(\Diamond_b\top \wedge \Box_b\Diamond_a\top) \wedge [\Uparrow](\Diamond_x\Diamond_a\top \to \Box_b\Box_b\Diamond_a\top)\bigr);
    \end{aligned}
    $$

- with $E = \{(\mathit{up}, \mathit{left}), (\mathit{up}, \mathit{right}), (\mathit{down}, \mathit{left}), (\mathit{down}, \mathit{right}), (\mathit{left}, \mathit{up}), (\mathit{left}, \mathit{down}), (\mathit{right}, \mathit{up}), (\mathit{right}, \mathit{down})\}$,

    $$
    \begin{aligned}
    \mathit{inverse} &= \Box_b[\Uparrow]\bigl(\Box_a\bot \to (\Box_{\mathit{up}}\Box_{\mathit{down}}\Box_a\bot \wedge \Box_{\mathit{down}}\Box_{\mathit{up}}\Box_a\bot \wedge \Box_{\mathit{left}}\Box_{\mathit{right}}\Box_a\bot \wedge \Box_{\mathit{right}}\Box_{\mathit{left}}\Box_a\bot)\bigr),\\
    \mathit{commute} &= \Box_b[\Uparrow]\bigwedge_{(x,y) \in E}(\Diamond_x\Diamond_y\Box_a\bot \to \Box_y\Box_x\Box_a\bot);
    \end{aligned}
    $$

- and the tiling conditions are, with $e_c$ standing for $\mathit{north}_c$, $\mathit{south}_c$, $\mathit{east}_c$ or $\mathit{west}_c$ as $e$ is $\mathit{north}$, $\mathit{south}$, $\mathit{east}$ or $\mathit{west}$,

    $$
    \begin{aligned}
    \mathit{one\_tile} &= \Box_b\Bigl(\bigvee_{i \in \mathit{types}} p_i \wedge \bigwedge_{i \ne j \in \mathit{types}} \neg(p_i \wedge p_j)\Bigr),\\
    \mathit{one\_color} &= \bigwedge_{e \in \{\mathit{north}, \mathit{south}, \mathit{east}, \mathit{west}\}} \Box_b\bigwedge_{c \in C}\Bigl(e_c \to \bigwedge_{d \in C \setminus \{c\}}\neg e_d\Bigr),\\
    \mathit{tile\_colors} &= \Box_b\bigwedge_{i \in \mathit{types}}\bigl(p_i \to (\mathit{north}_{i(\mathit{north})} \wedge \mathit{south}_{i(\mathit{south})} \wedge \mathit{east}_{i(\mathit{east})} \wedge \mathit{west}_{i(\mathit{west})})\bigr),\\
    \mathit{tile\_match} &= \Box_b\bigwedge_{c \in C}\bigl((\mathit{north}_c \to \Box_{\mathit{up}}\mathit{south}_c) \wedge (\mathit{west}_c \to \Box_{\mathit{left}}\mathit{east}_c)\bigr).
    \end{aligned}
    $$

The page assumes that the propositional variables named above are pairwise distinct, that $\top$, $\bot$ and empty conjunctions and disjunctions are read as above, and that the index set written $\mathit{tiles}$ in the source's $\mathit{one\_tile}$ and $\mathit{tile\_colors}$ is $\mathit{types}$.

## Remarks

The source fixes the setting: "Let $P$ be a countable set of propositional variables and $A$ a finite set of agents. We assume that $|A| \ge 6$." (Section 2, accepted manuscript p. 4), and introduces the variables in words: "For every $i \in \mathit{types}$ we then use a propositional variable $p_i$ to represent “the current state contains a tile of type $i$.” For every $c \in C$ we use propositional variables $\mathit{north}_c$ (resp. $\mathit{south}_c$, $\mathit{east}_c$, $\mathit{west}_c$) to represent the northern (resp. southern, eastern, western) edge of the current tile having color $c$. Finally, we use relations $\mathit{up}$, $\mathit{down}$, $\mathit{left}$ and $\mathit{right}$ to represent one tile being above, below, to the left and to the right, respectively, of the current tile." and "In order to distinguish $s_0$ from the states that are part of the grid we use the propositional variable $p$, which holds on $s_0$ but not on any $(n, m)$." (Section 3.2, accepted manuscript p. 6). It writes "We use $\vee$, $\to$, $\leftrightarrow$, $\Diamond$, $\langle U\rangle$, $\langle\updownarrow\rangle$, $\bigvee$ and $\bigwedge$ in the usual way as abbreviations." and "for $B \subseteq A$ we use $(\varphi, B, \psi)$ as an abbreviation for $\{(\varphi, a, \psi) \mid a \in B\}$" (Section 2, accepted manuscript p. 4), and uses $\top$ and $\bot$ without defining them. Its $\mathit{one\_tile}$ and $\mathit{tile\_colors}$ take their index $i$ over "$\mathit{tiles}$" (Definition 5, accepted manuscript p. 8), a set the source does not define; the source's own proofs read it as $\mathit{types}$, as in "$V(p_i) = \{(n, m) \mid \mathit{tiling}(n, m) = i\}$ for $i \in \mathit{tiles}$" (proof of Lemma 1, accepted manuscript p. 9) and "Then $\mathit{one\_tile}$ guarantees that $s_1$ has exactly one tile type" (proof of Lemma 5, accepted manuscript p. 18). The source writes $\mathit{one\_color}$ as four conjuncts, one for each side; the page groups them by the side $e$. The page adds the distinctness of the variables, the readings of $\top$, $\bot$ and empty conjunctions and disjunctions, the reading of $\mathit{tiles}$ as $\mathit{types}$, and the abbreviation $\theta_x$.

## Depends on

- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 2, p. 4 (the setting and the abbreviations); Section 3.1, Definition 4, p. 6 (tile types); Section 3.2, pp. 6–8, Definition 5 and the text before it.
