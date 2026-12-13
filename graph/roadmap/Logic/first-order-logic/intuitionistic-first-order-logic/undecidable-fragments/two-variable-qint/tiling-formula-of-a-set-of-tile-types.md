# The formulas $\psi_T$ and $\varphi_T$ of a finite set of tile types

A *tile type* is a four-tuple $t = (\mathit{left}(t), \mathit{right}(t), \mathit{up}(t), \mathit{down}(t))$ of colors, the colors of the left, right, upper and lower edges of a [Wang tile](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md): $\mathit{left}(t) = t_W$, $\mathit{right}(t) = t_E$, $\mathit{up}(t) = t_N$ and $\mathit{down}(t) = t_S$. The page assumes that colors are natural numbers. Let $T$ be a finite set of tile types, given with a listing $t_1, \dots, t_k$ of its distinct elements ($k \geq 0$).

The page assumes pairwise distinct predicate letters of the language of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md): two binary letters $\mathit{succ}_H$ and $\mathit{succ}_V$, a monadic letter $D$ and monadic letters $P_1, P_2, \dots$, and writes $P_{t_i}$ for $P_i$, $1 \leq i \leq k$. A conjunction or disjunction over tile types follows the listing, one over pairs $(t, t')$ of tile types follows the lexicographic order of the listing, and each, like every $\wedge$ below, is bracketed to the right; an empty conjunction is $\bot \to \bot$ and an empty disjunction is $\bot$. A quantifier, like a large conjunction or disjunction sign, applies to the shortest formula that follows it, and $\wedge$ and $\vee$ bind more tightly than $\to$.

The formula $\psi_T$ is the conjunction of the following sentences (1)–(6), in this order:

$$
\forall x \bigvee_{t \in T} \Big( P_t(x) \wedge \bigwedge_{t' \in T,\ t' \neq t} \big( P_{t'}(x) \to \bot \big) \Big), \qquad (1)
$$

$$
\bigwedge_{t, t' \in T,\ \mathit{right}(t) \neq \mathit{left}(t')} \forall x \forall y\, \big( \mathit{succ}_H(x, y) \wedge P_t(x) \wedge P_{t'}(y) \to \bot \big), \qquad (2)
$$

$$
\bigwedge_{t, t' \in T,\ \mathit{up}(t) \neq \mathit{down}(t')} \forall x \forall y\, \big( \mathit{succ}_V(x, y) \wedge P_t(x) \wedge P_{t'}(y) \to \bot \big), \qquad (3)
$$

$$
\forall x \exists y\, \mathit{succ}_H(x, y) \wedge \forall x \exists y\, \mathit{succ}_V(x, y), \qquad (4)
$$

$$
\forall x \forall y\, \big( \mathit{succ}_V(x, y) \vee (\mathit{succ}_V(x, y) \to \bot) \big), \qquad (5)
$$

$$
\forall x \forall y\, \Big[ \mathit{succ}_V(x, y) \wedge \exists x\, \big( D(x) \wedge \mathit{succ}_H(y, x) \big) \to \forall y\, \Big( \mathit{succ}_H(x, y) \to \forall x\, \big( D(x) \to \mathit{succ}_V(y, x) \big) \Big) \Big], \qquad (6)
$$

and

$$
\varphi_T = \psi_T \to \exists x\, \big( D(x) \to \bot \big).
$$

The sentences (1)–(6) have no individual variables other than $x$ and $y$, so $\psi_T$ and $\varphi_T$ are [two-variable formulas](two-variable-fragment-qint-2.md) without free variables.

## Remarks

The source takes "a finite set $T$ of *tile types* that are four-tuples of colours $t = (\mathit{left}(t), \mathit{right}(t), \mathit{up}(t), \mathit{down}(t))$" (p. 3) and states: "To this end, given a finite set $T$ of tile types, define a formula $\psi_T$ to be the conjunction the following sentences (1)–(6):" (p. 4), displaying (1)–(6) as above, and "Now, let $\varphi_T = \psi_T \to \exists x\, (D(x) \to \bot)$." (p. 4). Its reduction goes "to the complement of $\mathbf{QInt(2)}$, that is, to the set of two-variable formulas that are refutable in some first-order intuitionistic Kripke models" (p. 3). The page reads the source's tile types as Wang tiles, with left, right, up and down for west, east, north and south. The source does not fix the predicate symbols; the page adds the colors as natural numbers, the choice of letters, the listing of $T$, the order and bracketing of conjunctions and disjunctions, the readings of empty conjunctions and disjunctions, and the conventions on the scope of quantifiers and connectives.

## Depends on

- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)
- [The two-variable fragment $\mathbf{QInt}(2)$](two-variable-fragment-qint-2.md)

## Proof depends on

None.

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, proof of Theorem 1, pp. 3–4 (tile types, the sentences (1)–(6), $\psi_T$ and $\varphi_T$).
