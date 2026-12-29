# Variable renaming of a binary decision diagram

For two disjoint lists of variables $\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ of equal length $k \ge 0$ whose $2k$ entries are pairwise distinct, and an assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$, let $\sigma_{\bar v \leftarrow \bar w}$ be the assignment sending $v_i$ to $\sigma(w_i)$ for each $1 \le i \le k$ and every $u \notin \{v_1, \dots, v_k\}$ to $\sigma(u)$. Given a [binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md) $t$ whose [evaluation](reduced-ordered-binary-decision-diagrams-canonic/eval.md) $t.\mathrm{eval}$ depends only on $\{v_1, \dots, v_k\}$, the *simultaneously renamed switching function* $t_{\bar v \to \bar w} : (\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}$ is defined by

$$
t_{\bar v \to \bar w}(\sigma) = t.\mathrm{eval}\bigl(\sigma_{\bar v \leftarrow \bar w}\bigr).
$$

The *simultaneous variable renaming* $\mathrm{rename}(\bar v, \bar w, t)$ denotes a [reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDD) whose evaluation equals $t_{\bar v \to \bar w}$.

## Depends on

- [Binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md)
- [Evaluation of a binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/eval.md)
- [Reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md)

## Proof depends on

None.

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slide 34/47 (universality and canonicity of ROBDDs: every switching function on a finite variable set has a unique ROBDD up to isomorphism).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (renaming distinct state variables $x_i$ into disjoint distinct primed copies $x'_i$).
