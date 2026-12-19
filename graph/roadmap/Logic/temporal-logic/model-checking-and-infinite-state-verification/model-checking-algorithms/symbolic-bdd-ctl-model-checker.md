# Symbolic BDD model checker for CTL

Fix a finite [Kripke structure](../../temporal-specification/kripke-structures-with-initial-states.md) $M = (T, I, L)$ over a finite state set $S$ and a set $AP$ of atomic propositions, equipped with a [BDD encoding](bdd-encoding-of-a-finite-kripke-structure.md) $(B_S, R, (B_a)_{a \in AP})$ under an injective encoding $\mathrm{enc} : S \to \{0, 1\}^n$ and disjoint lists $\bar v = (v_1, \dots, v_n)$ and $\bar v' = (v'_1, \dots, v'_n)$ of $n$ pairwise distinct variables.

Using [binary decision diagrams](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/bdd.md), [Bryant's apply operation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/apply.md), [existential quantification](../../../propositional-logic/binary-decision-diagrams/restriction-quantification-and-satisfying-paths/exists-var.md) and [variable renaming](../../../propositional-logic/binary-decision-diagrams/variable-renaming-of-a-bdd.md), define the following operations on [reduced ordered binary decision diagrams](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDDs) representing subsets of $S$ (with respect to $\mathrm{enc}$ and $\bar v$):

1. **Relative negation and conjunction.** For ROBDDs $B, B_1, B_2$ representing subsets of $S$,

    $$
    \mathrm{not}_{\mathrm{BDD}}(B) = \mathrm{apply}\bigl((u, x) \mapsto u \wedge \neg x,\, B_S,\, B\bigr), \qquad \mathrm{and}_{\mathrm{BDD}}(B_1, B_2) = \mathrm{apply}(\wedge, B_1, B_2).
    $$

2. **Symbolic existential predecessor.** For an ROBDD $B$ representing a subset of $S$, let $B' = \mathrm{rename}(\bar v, \bar v', B)$ and define

    $$
    \mathrm{EX}_{\mathrm{BDD}}(B) = \exists v'_1 \cdots \exists v'_n.\ \mathrm{apply}(\wedge, R, B'),
    $$

    where the single-variable existential quantifications $\mathrm{existsVar}$ are folded with $v'_1$ outermost (leaving $\mathrm{apply}(\wedge, R, B')$ when $n = 0$).

3. **Symbolic existential until.** For ROBDDs $B_\varphi$ and $B_\psi$ representing subsets of $S$, define the sequence $(Z_j)_{j \ge 0}$ by

    $$
    Z_0 = \mathrm{leaf}(\mathrm{false}), \qquad Z_{j+1} = \mathrm{apply}\bigl(\vee,\, B_\psi,\, \mathrm{apply}(\wedge,\, B_\varphi,\, \mathrm{EX}_{\mathrm{BDD}}(Z_j))\bigr).
    $$

    Define $\mathrm{EU}_{\mathrm{BDD}}(B_\varphi, B_\psi)$ to be $Z_k$ for the least $k \ge 0$ with $Z_{k+1} = Z_k$.

4. **Symbolic existential globally.** For an ROBDD $B_\varphi$ representing a subset of $S$, define the sequence $(Z_j)_{j \ge 0}$ by

    $$
    Z_0 = B_S, \qquad Z_{j+1} = \mathrm{apply}\bigl(\wedge,\, B_\varphi,\, \mathrm{EX}_{\mathrm{BDD}}(Z_j)\bigr).
    $$

    Define $\mathrm{EG}_{\mathrm{BDD}}(B_\varphi)$ to be $Z_k$ for the least $k \ge 0$ with $Z_{k+1} = Z_k$.

**Symbolic CTL model checker.** For every [CTL formula](../../computation-tree-logic/formula.md) $\varphi$ over $AP$, define the diagram $\mathrm{Check}(\varphi)$ by structural recursion on $\varphi$:

- $\mathrm{Check}(\mathrm{atom}\, a) = B_a$,
- $\mathrm{Check}(\top) = B_S$,
- $\mathrm{Check}(\neg \varphi) = \mathrm{not}_{\mathrm{BDD}}(\mathrm{Check}(\varphi))$,
- $\mathrm{Check}(\varphi \wedge \psi) = \mathrm{and}_{\mathrm{BDD}}(\mathrm{Check}(\varphi), \mathrm{Check}(\psi))$,
- $\mathrm{Check}(\mathsf{EX}\,\varphi) = \mathrm{EX}_{\mathrm{BDD}}(\mathrm{Check}(\varphi))$,
- $\mathrm{Check}(\mathsf{E}[\varphi\,\mathsf{U}\,\psi]) = \mathrm{EU}_{\mathrm{BDD}}(\mathrm{Check}(\varphi), \mathrm{Check}(\psi))$,
- $\mathrm{Check}(\mathsf{EG}\,\varphi) = \mathrm{EG}_{\mathrm{BDD}}(\mathrm{Check}(\varphi))$,
- $\mathrm{Check}(\mathsf{A}[\varphi\,\mathsf{U}\,\psi]) = \mathrm{not}_{\mathrm{BDD}}\bigl(\mathrm{apply}\bigl(\vee,\, \mathrm{EU}_{\mathrm{BDD}}(\bar\psi,\, \mathrm{and}_{\mathrm{BDD}}(\bar\varphi, \bar\psi)),\, \mathrm{EG}_{\mathrm{BDD}}(\bar\psi)\bigr)\bigr)$, where $\bar\varphi = \mathrm{not}_{\mathrm{BDD}}(\mathrm{Check}(\varphi))$ and $\bar\psi = \mathrm{not}_{\mathrm{BDD}}(\mathrm{Check}(\psi))$.

## Remarks

The source's claims beyond the statement above. Katoen (Lecture 19, slides 23/40–24/40) initializes the $\mathsf{EU}$ iteration at $f_0 = B_\psi$ with $f_{j+1} = f_j \vee (B_\varphi \wedge \mathrm{EX}_{\mathrm{BDD}}(f_j))$ and the $\mathsf{EG}$ iteration at $f_0 = B_\varphi$ with $f_{j+1} = f_j \wedge \mathrm{EX}_{\mathrm{BDD}}(f_j)$, terminating when $f_j = f_{j-1}$. Burch, Clarke, McMillan, Dill and Hwang (Section 6, p. 155) and Clarke (Lecture 4, slide `Symbolic Model Checking` introducing `Check` and slide `Other Operators` rewriting `A[f U g]`) take $\mathsf{AX}$, $\mathsf{EF}$, $\mathsf{AF}$, $\mathsf{AG}$ and $\mathsf{AU}$ as syntactic abbreviations rewritten in terms of $\neg$, $\wedge$, $\mathsf{EX}$, $\mathsf{EU}$ and $\mathsf{EG}$ on total Kripke structures; the $\mathsf{AU}$ clause above handles the primitive universal-until constructor of [CTL formulas](../../computation-tree-logic/formula.md) by that rewriting.

## Depends on

- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)
- [CTL formulas](../../computation-tree-logic/formula.md)
- [Binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/bdd.md)
- [Reduced ordered binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md)
- [Bryant's apply operation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/apply.md)
- [Existential quantification of a diagram](../../../propositional-logic/binary-decision-diagrams/restriction-quantification-and-satisfying-paths/exists-var.md)
- [Variable renaming of a binary decision diagram](../../../propositional-logic/binary-decision-diagrams/variable-renaming-of-a-bdd.md)
- [BDD encoding of a finite Kripke structure](bdd-encoding-of-a-finite-kripke-structure.md)

## Proof depends on

None.

## Sources

- J. R. Burch, E. M. Clarke, K. L. McMillan, D. L. Dill and L. J. Hwang, "Symbolic Model Checking: $10^{20}$ States and Beyond", *Information and Computation* 98(2):142–170, 1992, [doi:10.1016/0890-5401(92)90017-A](https://doi.org/10.1016/0890-5401(92)90017-A), author's copy at <https://www.cs.cmu.edu/~emc/papers/Papers%20In%20Refereed%20Journals/92_symbolic_1020states_beyond.pdf>, Section 4, Fig. 2, pp. 149–151 (BDD fixed-point iteration from the false BDD until equality), and Sections 6–6.1, pp. 155–156 (CTL rewriting and fixed-point characterizations of $\mathbf{EX}$, $\mathbf{EG}$ and $\mathbf{EU}$).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slides 22/40–24/40 (symbolic backward image and iterative computation of $\mathrm{Sat}(\exists(C\,\mathsf{U}\,B))$ and $\mathrm{Sat}(\exists\Box B)$ on represented state sets until equality).
- E. M. Clarke, Jr., *Model Checking IV: Symbolic Model Checking*, Carnegie Mellon University, 15-817, Fall 2009, Lecture 4 slides, <https://www.cs.cmu.edu/afs/cs.cmu.edu/usr/emc/www/15817-f09/lecture4.pdf>, slide `Symbolic Model Checking` (recursive `Check`), the three slides `Symbolic Model Checking (Cont.)` defining `CheckEX`, `CheckEU` and `CheckEG`, and slide `Other Operators` (rewriting `A[f U g]`).
- E. M. Clarke, O. Grumberg and D. A. Peled, *Model Checking*, MIT Press, 1999 (not read; unverified).
