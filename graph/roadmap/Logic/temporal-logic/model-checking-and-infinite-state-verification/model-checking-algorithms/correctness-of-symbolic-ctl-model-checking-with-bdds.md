# Correctness of symbolic CTL model checking with BDDs

Let $M = (T, I, L)$ be a finite [Kripke structure](../../temporal-specification/kripke-structures-with-initial-states.md) over a finite state set $S$ and atomic propositions $AP$ whose transition relation $T$ is [total](../../temporal-specification/serial-iff.md) (every state $s \in S$ has some $t \in S$ with $(s, t) \in T$), equipped with a [BDD encoding](bdd-encoding-of-a-finite-kripke-structure.md) $(B_S, R, (B_a)_{a \in AP})$ under an injective encoding $\mathrm{enc} : S \to \{0, 1\}^n$ and disjoint lists $\bar v = (v_1, \dots, v_n)$ and $\bar v' = (v'_1, \dots, v'_n)$ of $n$ pairwise distinct variables. Let $\mathrm{EX}_{\mathrm{BDD}}$, $\mathrm{EU}_{\mathrm{BDD}}$, $\mathrm{EG}_{\mathrm{BDD}}$ and $\mathrm{Check}$ be the operations of the [symbolic BDD model checker for CTL](symbolic-bdd-ctl-model-checker.md), write $\mathrm{Pre}_\exists$ for the [existential predecessor operator](../../computation-tree-logic/pre-exists.md), and write $s \models \varphi$ for [CTL satisfaction](../../computation-tree-logic/satisfies.md) on the unit-labelled transition system and valuation of $M$. Then:

1. **Convergence and correctness of $\mathrm{EU}_{\mathrm{BDD}}$.** For any [reduced ordered binary decision diagrams](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDDs) $B_\varphi$ and $B_\psi$ representing subsets $A, B \subseteq S$, the ascending sequence $Z_0 = \mathrm{leaf}(\mathrm{false})$, $Z_{j+1} = \mathrm{apply}(\vee, B_\psi, \mathrm{apply}(\wedge, B_\varphi, \mathrm{EX}_{\mathrm{BDD}}(Z_j)))$ stabilizes with $Z_{k+1} = Z_k$ at some $k \le |S|$, and $\mathrm{EU}_{\mathrm{BDD}}(B_\varphi, B_\psi) = Z_k$ is the unique ROBDD representing the least fixed point of $Z \mapsto B \cup (A \cap \mathrm{Pre}_\exists(Z))$ on subsets of $S$. In particular, when $A = \{s \in S \mid s \models \varphi\}$ and $B = \{s \in S \mid s \models \psi\}$ for [CTL formulas](../../computation-tree-logic/formula.md) $\varphi$ and $\psi$, $\mathrm{EU}_{\mathrm{BDD}}(B_\varphi, B_\psi)$ is the unique ROBDD representing $\{s \in S \mid s \models \mathsf{E}[\varphi\,\mathsf{U}\,\psi]\}$.
2. **Convergence and correctness of $\mathrm{EG}_{\mathrm{BDD}}$.** For any ROBDD $B_\varphi$ representing a subset $A \subseteq S$, the descending sequence $Z_0 = B_S$, $Z_{j+1} = \mathrm{apply}(\wedge, B_\varphi, \mathrm{EX}_{\mathrm{BDD}}(Z_j))$ stabilizes with $Z_{k+1} = Z_k$ at some $k \le |S|$, and $\mathrm{EG}_{\mathrm{BDD}}(B_\varphi) = Z_k$ is the unique ROBDD representing the greatest fixed point of $Z \mapsto A \cap \mathrm{Pre}_\exists(Z)$ on subsets of $S$. In particular, when $A = \{s \in S \mid s \models \varphi\}$ for a CTL formula $\varphi$, $\mathrm{EG}_{\mathrm{BDD}}(B_\varphi)$ is the unique ROBDD representing $\{s \in S \mid s \models \mathsf{EG}\,\varphi\}$.
3. **Correctness of $\mathrm{Check}$.** For every CTL formula $\varphi$ over $AP$, $\mathrm{Check}(\varphi)$ is the unique ROBDD representing $\{s \in S \mid s \models \varphi\}$ with respect to $\mathrm{enc}$ and $\bar v$: its [evaluation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval.md) depends only on $\{v_1, \dots, v_n\}$, evaluates to $\mathrm{false}$ whenever $\sigma(\bar v) \notin \mathrm{enc}(S)$, and for every $s \in S$ and every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$ with $\sigma(\bar v) = \mathrm{enc}(s)$,

    $$
    \mathrm{Check}(\varphi).\mathrm{eval}\,\sigma = \mathrm{true} \iff s \models \varphi.
    $$

## Remarks

The source's claims beyond the statement above. Burch, Clarke, McMillan, Dill and Hwang (Section 4, p. 151) note that BDD equivalence checking for fixed-point convergence takes constant time in shared canonical representations. They also show that iterative squaring can reduce the number of fixed-point iterations to logarithmic in the diameter of the state graph (Section 5, Theorem 1, pp. 151–152; see also Bryant 1992, Section 4.3, p. 19, for $\lceil \log_2 |A| \rceil$ steps on transitive closure), that checking a CTL formula on all initial states $I$ reduces to $\forall s\,(I(s) \to \varphi(s))$ (Section 6.1, p. 156), that fairness constraints can be incorporated via a nested fixed point (Section 6.2, p. 157), and that BDDs do not improve worst-case asymptotic complexity but empirically verified synchronous pipeline circuits with over $10^{20}$ states (Section 1, p. 143, and Section 10, pp. 163–167). Katoen (Lecture 19, slides 29/40–35/40) describes implementing Boolean operations on shared OBDDs via the if-then-else operator with unique and computed tables, bounding the size of $\mathrm{ITE}(g, f_1, f_2)$ by the product of the three ROBDD sizes.

## Depends on

- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)
- [Totality](../../temporal-specification/serial-iff.md)
- [CTL formulas](../../computation-tree-logic/formula.md)
- [Satisfaction of CTL formulas](../../computation-tree-logic/satisfies.md)
- [Existential predecessor operator](../../computation-tree-logic/pre-exists.md)
- [Binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/bdd.md)
- [Evaluation of a binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval.md)
- [Reduced ordered binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md)
- [Bryant's apply operation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/apply.md)
- [BDD encoding of a finite Kripke structure](bdd-encoding-of-a-finite-kripke-structure.md)
- [Symbolic BDD model checker for CTL](symbolic-bdd-ctl-model-checker.md)

## Proof depends on

- [Correctness of the symbolic BDD predecessor](correctness-of-symbolic-bdd-predecessor.md)
- [Apply computes the operation pointwise](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval-apply.md)
- [Apply preserves orderedness](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/ordered-from-apply.md)
- [Apply returns reduced diagrams](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/reduced-apply.md)
- [Reduced ordered diagrams are equal iff they have the same values](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eq-iff-eval-eq.md)
- [Existential next via the predecessor operator](../model-checking-for-computation-tree-logic/exists-next-iff-pre-exists.md)
- [Existential until as a least fixed point](../model-checking-for-computation-tree-logic/exists-until-eq-lfp.md)
- [$\mathsf{EG}$ is a greatest fixed point](../../computation-tree-logic/exists-globally-eq-gfp.md)
- [Classical form of $\mathsf{A}\lbrack \varphi\,\mathsf{U}\,\psi\rbrack$ on serial systems](../../computation-tree-logic/forall-until-iff-classical-of-serial.md)
- [Finite iteration from the empty set reaches a fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/lfp-fin-fixed.md)
- [Finite iteration from the whole type reaches a fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/gfp-fin-fixed.md)
- [Finite iteration computes the least fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-lfp-fin-iff-lfp.md)
- [Finite iteration computes the greatest fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-gfp-fin-iff-gfp.md)

## Sources

- J. R. Burch, E. M. Clarke, K. L. McMillan, D. L. Dill and L. J. Hwang, "Symbolic Model Checking: $10^{20}$ States and Beyond", *Information and Computation* 98(2):142–170, 1992, [doi:10.1016/0890-5401(92)90017-A](https://doi.org/10.1016/0890-5401(92)90017-A), author's copy at <https://www.cs.cmu.edu/~emc/papers/Papers%20In%20Refereed%20Journals/92_symbolic_1020states_beyond.pdf>, Section 2, p. 145 (BDD canonicity), Section 4, Fig. 2, pp. 149–151 (finite monotone fixed-point iteration detected by syntactic BDD equality $Z_{i+1} = Z_i$), Section 5, Theorem 1, pp. 151–152 (iterative squaring), Sections 6–6.1, pp. 155–156 (CTL syntax, rewriting, fixed-point characterizations and initial-state check), Section 6.2, p. 157 (fairness), Section 1, p. 143, and Section 10, pp. 163–167 (heuristic value and synchronous pipeline verification).
- R. E. Bryant, "Symbolic Boolean Manipulation with Ordered Binary-Decision Diagrams", *ACM Computing Surveys* 24(3):293–318, 1992, [doi:10.1145/136035.136043](https://doi.org/10.1145/136035.136043), author's June 1992 copy at <https://www.cs.ubc.ca/~ajh/courses/cpsc513/bryant-bdd-acmcs92.pdf>, Section 1.2, p. 5, Section 4, p. 17, and Section 4.3, p. 19 (OBDD canonicity transferring fixed-point convergence to diagram equality, and iterative squaring).
- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slides 7/47 and 34/47 (ROBDD canonicity).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slides 22/40–24/40 (termination of symbolic `EU` and `EG` on ROBDD equality $f_j = f_{j-1}$) and slides 29/40–35/40.
- E. M. Clarke, Jr., *Model Checking IV: Symbolic Model Checking*, Carnegie Mellon University, 15-817, Fall 2009, Lecture 4 slides, <https://www.cs.cmu.edu/afs/cs.cmu.edu/usr/emc/www/15817-f09/lecture4.pdf>, slide `Symbolic Model Checking` (recursive `Check`), the three slides `Symbolic Model Checking (Cont.)` defining `CheckEX`, `CheckEU` (detecting convergence via canonical OBDD equality $Z_i = Z_{i+1}$) and `CheckEG`, and slide `Other Operators` (rewriting `A[f U g]`).
- E. M. Clarke, O. Grumberg and D. A. Peled, *Model Checking*, MIT Press, 1999 (not read; unverified).
