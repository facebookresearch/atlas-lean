# The grid formula of a set of tiles with a designated tile

Let $C$ be a finite set of colours and $T = \{\tau_1, \dots, \tau_n\}$ a finite set of tiles, each a function $\tau_i : \{\mathsf{north}, \mathsf{south}, \mathsf{east}, \mathsf{west}\} \to C$ (a [Wang tile](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) with these edge colours), and let $\tau^* \in T$ be a designated tile. Take the language of [APALC](../apalc.md), as defined on the page on [quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md), over the three agents $h$ (horizontal), $v$ (vertical) and $s$ (square), with the following distinct propositional variables: $\mathsf{north}$, $\mathsf{south}$, $\mathsf{east}$, $\mathsf{west}$ and $\mathsf{centre}$; a variable $c$ for each colour $c \in C$; and a variable $p_i$ for each tile $\tau_i$. Write $p^*$ for the variable $p_i$ of the tile $\tau_i = \tau^*$, $\tau_i(q)$ also for the variable of the colour $\tau_i(q)$, and $\mathsf{Position} = \{\mathsf{north}, \mathsf{south}, \mathsf{east}, \mathsf{west}, \mathsf{centre}\}$. Here $\Box_a$ is the knowledge operator of agent $a$ and $\Diamond_a = \neg\Box_a\neg$, $\blacksquare_G$ is the common knowledge operator of the group $G$ (written $\Box_G$ on the linked page) and $\blacklozenge_G = \neg\blacksquare_G\neg$, $[\psi]$ is the public announcement of $\psi$, and $[!]$ is the arbitrary announcement quantifier. Define

$$
\begin{aligned}
\mathit{one\_colour} &:= \bigvee_{c \in C}\Big(c \wedge \bigwedge_{d \in C \setminus \{c\}} \neg d\Big), &
\mathit{all\_parts} &:= \Box_s\bigvee_{q \in \mathsf{Position}} q \wedge \bigwedge_{q \in \mathsf{Position}} \Diamond_s q, \\
\mathit{hor} &:= \bigwedge_{q \in \{\mathsf{north}, \mathsf{south}, \mathsf{centre}\}} (q \to \Box_h q), &
\mathit{vert} &:= \bigwedge_{q \in \{\mathsf{east}, \mathsf{west}, \mathsf{centre}\}} (q \to \Box_v q), \\
\mathit{one\_pos} &:= \bigvee_{q \in \mathsf{Position}}\Big(q \wedge \bigwedge_{q' \in \mathsf{Position} \setminus \{q\}} \neg q'\Big), &
\mathit{one\_tile} &:= \bigvee_{\tau_i \in T}\Big(p_i \wedge \Box_s p_i \wedge \bigwedge_{\tau_j \in T \setminus \{\tau_i\}} \neg p_j\Big),
\end{aligned}
$$

$$
\mathit{state\_col} := \bigwedge_{\tau_i \in T}\Big(p_i \to \bigwedge_{q \in \mathsf{Position} \setminus \{\mathsf{centre}\}} (q \to \tau_i(q))\Big),
$$

$$
\psi_{\mathit{tile}} := \mathit{one\_colour} \wedge \mathit{all\_parts} \wedge \mathit{hor} \wedge \mathit{vert} \wedge \mathit{one\_pos} \wedge \mathit{one\_tile} \wedge \mathit{state\_col},
$$

$$
\begin{aligned}
\mathit{adj\_tiles} &:= \bigwedge_{c \in C}\big((\mathsf{north} \wedge c \to \Diamond_v\mathsf{south} \wedge \Box_v c) \wedge (\mathsf{east} \wedge c \to \Diamond_h\mathsf{west} \wedge \Box_h c)\big), \\
\mathit{init} &:= \blacklozenge_{\{h,v,s\}}\big(\blacksquare_{\{v,s\}}(\mathsf{west} \to \Box_h\mathsf{west}) \wedge \blacksquare_{\{h,s\}}(\mathsf{south} \to \Box_v\mathsf{south})\big).
\end{aligned}
$$

With the abbreviations $\Box_{\mathit{up}}\varphi := \Box_s(\mathsf{north} \to \Box_v(\mathsf{south} \to \varphi))$ and $\Box_{\mathit{right}}\varphi := \Box_s(\mathsf{east} \to \Box_h(\mathsf{west} \to \varphi))$, and their duals $\Diamond_{\mathit{up}} = \neg\Box_{\mathit{up}}\neg$ and $\Diamond_{\mathit{right}} = \neg\Box_{\mathit{right}}\neg$, define

$$
\begin{aligned}
\mathit{up} &:= [!](\Diamond_{\mathit{up}}\Diamond_s\mathsf{centre} \to \Box_{\mathit{up}}\Diamond_s\mathsf{centre}), &
\mathit{right} &:= [!](\Diamond_{\mathit{right}}\Diamond_s\mathsf{centre} \to \Box_{\mathit{right}}\Diamond_s\mathsf{centre}), \\
\mathit{right\&up} &:= [!](\Diamond_{\mathit{right}}\Diamond_{\mathit{up}}\Diamond_s\mathsf{centre} \to \Box_{\mathit{up}}\Box_{\mathit{right}}\Diamond_s\mathsf{centre}), &
\mathit{up\&right} &:= [!](\Diamond_{\mathit{up}}\Diamond_{\mathit{right}}\Diamond_s\mathsf{centre} \to \Box_{\mathit{right}}\Box_{\mathit{up}}\Diamond_s\mathsf{centre}),
\end{aligned}
$$

$$
\mathit{no\_change} := \bigwedge_{q, q' \in \mathsf{Position}} [!]\big((q \wedge \Diamond_s q') \to (\Box_h(q \to \Diamond_s q') \wedge \Box_v(q \to \Diamond_s q'))\big),
$$

$$
\psi_{x\&y} := \mathit{up} \wedge \mathit{right} \wedge \mathit{right\&up} \wedge \mathit{up\&right} \wedge \mathit{no\_change}, \qquad
\mathit{tile\_left} := p^* \to \Box_s(\mathsf{west} \to \Box_h\mathsf{west}).
$$

The *grid formula* of $T$ and $\tau^*$ is

$$
\Psi_T := \blacksquare_{\{h,v,s\}}(\psi_{\mathit{tile}} \wedge \mathit{adj\_tiles} \wedge \mathit{init} \wedge \psi_{x\&y} \wedge \mathit{tile\_left}).
$$

In these formulas $\neg$ and the modal operators bind more tightly than $\wedge$, and $\wedge$ more tightly than $\to$; an indexed $\bigvee$ or $\bigwedge$ applies to the formula directly after it, a single variable or a bracketed formula, so that $\mathit{all\_parts}$ is $(\Box_s\bigvee_{q} q) \wedge \bigwedge_{q} \Diamond_s q$; $\alpha \vee \beta$ abbreviates $\neg(\neg\alpha \wedge \neg\beta)$ and $\alpha \to \beta$ abbreviates $\neg(\alpha \wedge \neg\beta)$. The page assumes that each indexed conjunction and disjunction is taken in a fixed order of its index set, bracketed to the right, with an empty conjunction (when $C$ or $T$ has a single element) read as $\mathsf{north} \vee \neg\mathsf{north}$.

## Remarks

The source introduces the variables: "For our construction we will require five propositional variables — north, south, east, west and centre — to designate the corresponding sides of tiles. Additionally, we will have designated propositional variables for each colour in $C$, and for each tile $\tau_i \in \mathrm T$ there is a propositional variable $p_i$ that represents this tile. Finally, we will use $p^*$ for the special $\tau^*$." (Section 3.1, p. 264). The page reads $p^*$ as the variable $p_i$ of the tile $\tau_i = \tau^*$ and adds the requirement that the variables be distinct.

The source prints $\mathit{state\_col}$ with an outer disjunction: "Next, we force each state in a tile to satisfy exactly one atom corresponding to their designated colour: $\mathit{state\_col} := \bigvee_{\tau_i \in \mathrm T}\big(p_i \to \bigwedge_{q \in \mathsf{Position}\setminus\{\mathsf{centre}\}}(q \to \tau_i(q))\big)$" (Section 3.1, p. 265). As printed, the formula holds at every state at which some tile variable is false; the page departs from the printed formula and takes the outer connective to be a conjunction, which states the property that the sentence before the formula describes and that the source's proof of Lemma 2 uses: "Furthermore, state col then guarantees that each side of a grid point has the colour corresponding to the tile, and adj tiles guaranteees that the tile colours match." (Section 3.1, p. 268).

The source states that $\Psi_{\mathrm T}$ is built from these parts: "Now, by adding a common knowledge modality for all agents, we force all of the aforementioned formulas to hold everywhere in the grid." (Section 3.1, p. 266). Its language (Definition 2.1, p. 262) has $\neg$ and $\wedge$ as its only Boolean connectives; the page adds the readings of $\vee$, $\to$ and the empty conjunction, the binding conventions, and the order and bracketing of the indexed conjunctions and disjunctions.

## Depends on

- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md)
- [APALC](../apalc.md)

## Sources

- R. Galimullin and L. B. Kuijer, "Satisfiability of arbitrary public announcement logic with common knowledge is Σ¹₁-hard", in *Proceedings of the Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2023)*, Electronic Proceedings in Theoretical Computer Science 379, 2023, pp. 260–271, <https://doi.org/10.4204/EPTCS.379.21>; read as arXiv:2307.05060v1, <https://arxiv.org/abs/2307.05060v1>, the published typeset version with the proceedings' page numbers: Definition 2.1, p. 262, and Section 3.1, pp. 264–266.
