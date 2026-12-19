# Translation of two equivalence relations into monadic Gödel logic

Fix two distinct unary predicate symbols $P_1$ and $P_2$ in a monadic first-order language (unary predicate symbols only, no constant or function symbols) for [Gödel chains](goedel-chains.md), with connectives $\wedge$, $\vee$, $\to$, $\bot$ (where $\varphi \leftrightarrow \psi$ abbreviates $(\varphi \to \psi) \wedge (\psi \to \varphi)$ and $\top$ abbreviates $\bot \to \bot$) and quantifiers $\forall$, $\exists$.

Let $S$ be a formula of the [classical first-order theory of two equivalence relations](classical-theory-of-two-equivalence-relations.md) $\mathbf{CE}$ in prenex conjunctive normal form,

$$
S = Q^* \bigwedge_{m=1}^{r} \left(\bigwedge_{j=1}^{p_m} (x_{m,j} \equiv^{(m,j)} y_{m,j}) \to \bigvee_{k=1}^{q_m} (u_{m,k} \equiv'^{(m,k)} v_{m,k})\right),
$$

where $Q^* = (Q_1 z_1)\cdots(Q_n z_n)$ with $n \geq 0$ and $Q_i \in \{\forall, \exists\}$, and each $\equiv^{(m,j)}$ and $\equiv'^{(m,k)}$ is either $\equiv_1$ or $\equiv_2$. Let $w$ be the first variable in the fixed effective enumeration $(v_i)_{i \in \mathbb{N}}$ of the individual variables that does not occur (free or bound) in $S$. The *monadic Gödel translation* $S^\sharp$ of $S$ is the monadic formula

$$
S^\sharp = Q^* \bigwedge_{m=1}^{r} \left(\bigwedge_{j=1}^{p_m} (P^{(m,j)}(x_{m,j}) \leftrightarrow P^{(m,j)}(y_{m,j})) \to \left[\left(\bigvee_{k=1}^{q_m} (P'^{(m,k)}(u_{m,k}) \leftrightarrow P'^{(m,k)}(v_{m,k}))\right) \vee (\exists w)P_1(w) \vee (\exists w)P_2(w)\right]\right),
$$

where $P^{(m,j)}$ is $P_1$ if $\equiv^{(m,j)}$ is $\equiv_1$ and $P_2$ if $\equiv^{(m,j)}$ is $\equiv_2$, and $P'^{(m,k)}$ is chosen in the same way from $\equiv'^{(m,k)}$. An empty conjunction denotes $\top$ and an empty disjunction denotes $\bot$; in particular, when $r = 0$, $S^\sharp = Q^* \top$.

## Remarks

The source's claims beyond the statement above. Baaz, Ciabattoni and Fermüller write the bound variable in $(\exists x)P_1(x) \vee (\exists x)P_2(x)$ as $x$ and do not spell out the empty conjunction and empty disjunction cases (Section 4, p. 7); the page chooses the first variable $w$ in the fixed effective enumeration $(v_i)_{i \in \mathbb{N}}$ not occurring in $S$ (so that $S \mapsto S^\sharp$ is a deterministic, computable syntactic map on formula codes) and fixes empty conjunctions as $\top$ and empty disjunctions as $\bot$.

## Depends on

- [Classical first-order theory of two equivalence relations](classical-theory-of-two-equivalence-relations.md)
- [Gödel chains](goedel-chains.md)

## Proof depends on

None.

## Sources

- M. Baaz, A. Ciabattoni and C. G. Fermüller, "Monadic Fragments of Gödel Logics: Decidability and Undecidability Results", in *Logic for Programming, Artificial Intelligence, and Reasoning (LPAR 2007)*, Lecture Notes in Computer Science 4790, Springer, 2007, pp. 77–91, doi:10.1007/978-3-540-75560-9_8 (not read; unverified); read in the authors' 15-page copy at <https://www.logic.at/staff/agata/lpar07.pdf>, whose page numbers are cited: Section 2, pp. 2–4 (monadic first-order Gödel syntax and derived connectives), and Section 4, p. 7 (the translation $S \mapsto S^\sharp$).
