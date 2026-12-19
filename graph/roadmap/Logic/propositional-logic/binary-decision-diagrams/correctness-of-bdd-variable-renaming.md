# Correctness of BDD variable renaming

Let $t$ be a [binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md) with [evaluation](reduced-ordered-binary-decision-diagrams-canonic/eval.md) $t.\mathrm{eval} : (\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}$, and let $t_{\bar v \to \bar w}$ and $\mathrm{rename}(\bar v, \bar w, t)$ be its [simultaneous variable renaming](variable-renaming-of-a-bdd.md).

**Simultaneous renaming to disjoint distinct variables.** Let $\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ be two disjoint lists of variables of equal length $k \ge 0$ whose $2k$ entries are pairwise distinct, and suppose $t$ is a [reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDD) whose evaluation depends only on $\{v_1, \dots, v_k\}$ (that is, $t.\mathrm{eval}\,\sigma_1 = t.\mathrm{eval}\,\sigma_2$ whenever $\sigma_1$ and $\sigma_2$ agree on $\{v_1, \dots, v_k\}$). Then there exists a unique ROBDD $r = \mathrm{rename}(\bar v, \bar w, t)$ representing the simultaneously renamed switching function $t_{\bar v \to \bar w}$:

1. For every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$,

    $$
    r.\mathrm{eval}\,\sigma = t.\mathrm{eval}\bigl(\sigma_{\bar v \leftarrow \bar w}\bigr).
    $$

2. The evaluation $r.\mathrm{eval}$ depends only on $\{w_1, \dots, w_k\}$.

## Depends on

- [Binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md)
- [Evaluation of a binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/eval.md)
- [Reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md)
- [Variable renaming of a binary decision diagram](variable-renaming-of-a-bdd.md)

## Proof depends on

- [Apply computes the operation pointwise](reduced-ordered-binary-decision-diagrams-canonic/eval-apply.md)
- [Apply preserves orderedness](reduced-ordered-binary-decision-diagrams-canonic/ordered-from-apply.md)
- [Apply returns reduced diagrams](reduced-ordered-binary-decision-diagrams-canonic/reduced-apply.md)
- [Restriction of a binary decision diagram](restriction-quantification-and-satisfying-paths/restrict.md)
- [Restriction yields an ROBDD](restriction-quantification-and-satisfying-paths/is-robdd-restrict.md)
- [Reduced ordered diagrams are equal iff they have the same values](reduced-ordered-binary-decision-diagrams-canonic/eq-iff-eval-eq.md)

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slides 34/47 and 36/47 (universality and canonicity of ROBDDs: every switching function on a finite variable set has a unique ROBDD, with no vertices for variables on which the function does not depend).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (renaming distinct state variables to disjoint distinct primed copies).
