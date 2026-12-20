# Van Fraassen's conflict account: maximal consistent subsets and agreement with SDL

Instead of postulating that obligations never conflict, one can derive "ought" statements from a background set of imperatives that may well conflict.

Van Fraassen's proposal, in Horty's reformulation, declares $B$ obligatory when making $B$ true is necessary for satisfying some maximal set of imperatives. Horty showed that this is the same as requiring $B$ to follow from some maximal consistent subset of the imperatives' contents, and that it agrees with standard deontic logic whenever the imperatives can all be satisfied together. None of these accounts is a normal modal logic: they define consequence from a set of imperatives, not a modal axiom system.

**Setting.** Fix a classical propositional language. A *valuation* $v$ assigns truth values to the atoms and is extended to all formulas by the truth tables, with $\bot$ false; a set of formulas is *consistent* if some valuation makes all its members true, and $F\vdash B$ means that every valuation making all members of $F$ true makes $B$ true. Let $I$ be a set of unconditional imperatives $!(B)$, and write $\mathrm{Cons}(I)=\{B : !(B)\in I\}$. The *score* of a valuation is $\mathrm{score}_I(v)=\{!(B)\in I : v\models B\}$.

- *Van Fraassen consequence:* $I\Vdash_F\mathsf{O}(B)$ iff there is a valuation $v_1\models B$ such that no valuation $v_2\models\neg B$ has $\mathrm{score}_I(v_1)\subseteq\mathrm{score}_I(v_2)$.
- *Conflict account:* $I\Vdash_C\mathsf{O}(B)$ iff $F\vdash B$ for *some* maximal consistent subset $F$ of $\mathrm{Cons}(I)$.
- *Disjunctive account:* $I\Vdash_D\mathsf{O}(B)$ iff $F\vdash B$ for *each* maximal consistent subset $F$ of $\mathrm{Cons}(I)$.

Here $F$ is a maximal consistent subset of $H$ when $F\subseteq H$, $F$ is consistent, and no consistent $G$ satisfies $F\subsetneq G\subseteq H$.

**Theorem.**

1. For every set $I$ of unconditional imperatives and every formula $B$: $I\Vdash_C\mathsf{O}(B)$ if and only if $I\Vdash_F\mathsf{O}(B)$.
2. If $\mathrm{Cons}(I)$ is consistent, then $I\Vdash_C\mathsf{O}(B)$ iff $I\Vdash_D\mathsf{O}(B)$ iff $\mathrm{Cons}(I)\vdash B$.
3. If $\mathrm{Cons}(I)$ is consistent and $B$ is a formula without $\mathsf{O}$, then these hold iff $I^{*}\models_{\mathrm{SDL}}\mathsf{O}(B)$, where $I^{*}=\{\mathsf{O}(B') : !(B')\in I\}$ and $\Gamma\models_{\mathrm{SDL}}A$ means that every standard deontic model in which all of $\Gamma$ holds at every world also has $A$ true at every world.

**Proof route.** Consequence and consistency are semantic in the setting above, so no proof calculus is needed.

- *Part 1.* If $F$ is a maximal consistent subset of $\mathrm{Cons}(I)$ with $F\vdash B$, take a valuation $v_1$ satisfying $F$; it satisfies $B$, and any $v_2$ with $\mathrm{score}_I(v_1)\subseteq\mathrm{score}_I(v_2)$ satisfies $F$ and hence $B$. Conversely, if $v_1$ witnesses $I\Vdash_F\mathsf{O}(B)$, the set $G=\{B'\in\mathrm{Cons}(I) : v_1\models B'\}$ is consistent and every valuation satisfying $G$ satisfies $B$; extend $G$ to a maximal consistent subset $F$ of $\mathrm{Cons}(I)$, which exists by Zorn's lemma because, by compactness, the union of a chain of consistent sets is consistent; then $F\vdash B$.
- *Part 2.* A consistent $\mathrm{Cons}(I)$ is its own unique maximal consistent subset.
- *Part 3, from $\mathrm{Cons}(I)\vdash B$.* Let $M$ be a standard deontic model in which every member of $I^{*}$ holds at every world, and let $\beta$ be accessible from a world $\alpha$. The truth value at $\beta$ of a formula without $\mathsf{O}$ is its truth-table value under the valuation $v_\beta$ of the atoms true at $\beta$ (induction on the formula). Every $B'\in\mathrm{Cons}(I)$ holds at $\beta$, so $v_\beta$ satisfies $\mathrm{Cons}(I)$, hence $B$; so $B$ holds at every world accessible from $\alpha$, and $\mathsf{O}(B)$ holds at $\alpha$.
- *Part 3, to $\mathrm{Cons}(I)\vdash B$.* Take the model $M_I$ whose worlds are the valuations, in which every world has access exactly to the valuations satisfying $\mathrm{Cons}(I)$, and in which an atom holds at a valuation when that valuation makes it true. Its accessibility relation is serial because $\mathrm{Cons}(I)$ is consistent, and every member of $I^{*}$ holds at every world. If $I^{*}\models_{\mathrm{SDL}}\mathsf{O}(B)$, then $\mathsf{O}(B)$ holds in $M_I$, so every valuation satisfying $\mathrm{Cons}(I)$ satisfies $B$.

**Properties.** Both accounts, extended to Boolean combinations of ought statements in the obvious way, are noncontradictory (no background set supports both $\mathsf{O}(B)$ and $\neg\mathsf{O}(B)$), are closed under classical consequence of the enjoined formula, and satisfy "ought implies can": only consistent formulas are enjoined. They differ on agglomeration. With $I=\{!(A),!(\neg A)\}$ the conflict account yields both $\mathsf{O}(A)$ and $\mathsf{O}(\neg A)$ and therefore must reject agglomeration; the disjunctive account yields neither and does satisfy agglomeration.

**Example.** If $D_1$ and $D_2$ (dining with each of two twins) are jointly unsatisfiable and $I=\{!(D_1),!(D_2)\}$, the maximal consistent subsets are $\{D_1\}$ and $\{D_2\}$. The conflict account gives the moral conflict $\mathsf{O}(D_1)$, $\mathsf{O}(D_2)$; the disjunctive account gives neither, but gives $\mathsf{O}(D_1\vee D_2)$.

**Limits.** These statements concern unconditional imperatives with no priority ordering; the source's general accounts handle conditional imperatives ordered by priority through a notion of binding prima facie oughts. Part 3 compares only with the non-nested fragment of SDL.

## Depends on

- [Standard deontic logic](standard-deontic-logic.md)
- [Truth-table evaluation](../../../propositional-logic/propositional-natural-deduction/eval-bool.md)
- [Satisfiable sets of propositions](../../../propositional-logic/propositional-natural-deduction/bool-satisfiable.md)

## Proof depends on

- [Zorn's lemma](../../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [Compactness](../../../propositional-logic/propositional-natural-deduction/bool-satisfiable-iff-forall-finset.md)
- [Satisfaction in a Kripke model](../../kripke-semantics/satisfies.md)

## Sources

- J. F. Horty, "Reasoning with moral conflicts", *Noûs* 37(4) (2003), 557–605, doi:[10.1046/j.1468-0068.2003.00452.x](https://doi.org/10.1046/j.1468-0068.2003.00452.x); published version posted on the author's publications page: [source text](http://www.horty.umiacs.io/articles/2001-rmc-pub.pdf), §2.2 (maximal consistent subsets; the conflict and disjunctive accounts; the twin example; attribution of the conflict account to van Fraassen 1973), §2.3 (noncontradiction, closure under consequence, ought implies can, agglomeration and the extreme example $\{!(A),!(\neg A)\}$), Appendix A.1 (score, van Fraassen consequence, Facts 1 and 2 with proofs), Appendix A.2 (standard deontic models, $I^{*}$, Facts 3 and 4 with proofs; the proof of Fact 4 builds the model on valuations with constant ideal set $|\mathrm{Consequent}[I]|$ used above, and argues the other direction from the normality of standard deontic logic, for which the semantic argument above substitutes).
