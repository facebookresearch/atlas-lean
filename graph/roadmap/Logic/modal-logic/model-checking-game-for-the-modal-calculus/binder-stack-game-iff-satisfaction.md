# Satisfaction is winning the binder-stack model-checking game

Let $M$ be a Kripke model, $\rho$ an environment, $\varphi$ a closed modal μ-calculus formula, and $w$ a world. Then $w$ satisfies $\varphi$ in $M$ under $\rho$ if and only if Verifier has a winning strategy from $(\varphi,w,[])$ in the binder-stack model-checking game with the least recurring binder priority deciding infinite play. The strategy depends only on the current position, which includes the stack. The set of worlds need not be finite and the relation need not be serial.

## Depends on

- [Kripke model](../kripke-semantics/kripke-model.md)
- [Formulas of the modal μ-calculus](../modal-calculus/mu-formula.md)
- [Closed modal μ-calculus formula](../modal-calculus/closed.md)
- [Satisfaction in the modal μ-calculus](../modal-calculus/sat.md)
- [Position of the μ-calculus model-checking game](game-position.md)
- [Priority of a game position](prio.md)
- [Parity winning condition](parity-win.md)
- [Verifier has a winning strategy](verifier-wins.md)

## Expansion

- Define a well-founded pre-model of a structure for $\varphi$: an annotation of states by subformulae of $\varphi$ that is locally consistent (a state carries a conjunction iff it carries both conjuncts, a disjunction iff at least one disjunct, $[a]\psi$ only if every $a$-successor carries $\psi$, $\langle a\rangle\psi$ only if some $a$-successor carries $\psi$, and a fixpoint formula or bound variable only together with the fixpoint's body), with a choice function picking one disjunct of each annotated disjunction and one $\psi$-annotated $a$-successor for each annotated $\langle a\rangle\psi$, such that on every maximal dependency trail the outermost fixpoint variable occurring infinitely often is a $\nu$-variable (Bradfield and Stirling, 2007, §3.6, p. 10).
- Prove that in a well-founded pre-model every state annotated with a subformula $\psi$ satisfies $\psi$ (Bradfield and Stirling, 2007, §3.6, Theorem 3.1, pp. 10–11).
- Prove that if $s\models\varphi$, the structure has a locally consistent annotation and a choice function that make it a well-founded pre-model (Bradfield and Stirling, 2007, §3.6, Theorem 3.2, pp. 10–11).

Its signature construction uses ordinal approximants, not just the finite-state approximants.

## Sources

- J. Bradfield and C. Stirling, [*Modal μ-calculi*](https://www.julianbradfield.org/Research/MLH-bradstir.pdf), *Handbook of Modal Logic*, Elsevier, 2007, §4.4, Theorem 4.6 (author copy, pp. 15–16): positional correctness, the outermost recurring variable rule, and the terminal rule for a modality with no successor. Theorem 4.6 refers back to §3.6, Theorems 3.1–3.2 (pp. 10–11).
