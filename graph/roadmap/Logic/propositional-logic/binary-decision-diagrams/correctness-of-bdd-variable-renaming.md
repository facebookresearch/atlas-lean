# Correctness of BDD variable renaming

Let $t$ be a [binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md) with [evaluation](reduced-ordered-binary-decision-diagrams-canonic/eval.md) $t.\mathrm{eval} : (\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}$, and let $t[w / v]$, $t_{\bar v \to \bar w}$ and $\mathrm{rename}(\bar v, \bar w, t)$ be its single-variable substitution and [variable renaming](variable-renaming-of-a-bdd.md). For an assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$, a variable $v \in \mathbb{N}$ and a Boolean $b \in \mathrm{Bool}$, write $\sigma[v \mapsto b]$ for the assignment sending $v$ to $b$ and every $u \ne v$ to $\sigma(u)$.

**Single-variable substitution.** For all $v, w \in \mathbb{N}$:

1. For every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$,

    $$
    \bigl(t[w / v]\bigr).\mathrm{eval}\,\sigma = t.\mathrm{eval}\bigl(\sigma[v \mapsto \sigma(w)]\bigr).
    $$

2. If $t$ is a [reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDD), then $t[w / v]$ is an ROBDD, and hence is the unique ROBDD with that evaluation.

**Simultaneous renaming to disjoint distinct variables.** Let $\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ be two disjoint lists of variables of equal length $k \ge 0$ whose $2k$ entries are pairwise distinct, and suppose $t$ is an ROBDD whose evaluation depends only on $\{v_1, \dots, v_k\}$ (that is, $t.\mathrm{eval}\,\sigma_1 = t.\mathrm{eval}\,\sigma_2$ whenever $\sigma_1$ and $\sigma_2$ agree on $\{v_1, \dots, v_k\}$). Then there exists a unique ROBDD $r = \mathrm{rename}(\bar v, \bar w, t)$ representing the simultaneously renamed switching function $t_{\bar v \to \bar w}$:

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

- R. E. Bryant, "Graph-Based Algorithms for Boolean Function Manipulation", *IEEE Transactions on Computers* C-35(8):677–691, 1986, [doi:10.1109/TC.1986.1676819](https://doi.org/10.1109/TC.1986.1676819), published copy at <https://www.cs.princeton.edu/~zkincaid/courses/fall18/readings/Bryant-bdds.pdf>, Section IV-E, eq. (2), p. 685 (correctness of functional composition from restriction and `Apply`), and Section VI, p. 689 (closure of reduced ordered diagrams under OBDD operations).
- R. E. Bryant, "Symbolic Boolean Manipulation with Ordered Binary-Decision Diagrams", *ACM Computing Surveys* 24(3):293–318, 1992, [doi:10.1145/136035.136043](https://doi.org/10.1145/136035.136043), author's June 1992 copy at <https://www.cs.ubc.ca/~ajh/courses/cpsc513/bryant-bdd-acmcs92.pdf>, Section 1.2, p. 5 (canonicity and independence from absent variables), Section 2, p. 10, Section 3, p. 11 (closure of OBDDs under sequences of operations), and Section 3.3, p. 15 (composition via restrictions and `APPLY`).
- J. R. Burch, E. M. Clarke, K. L. McMillan, D. L. Dill and L. J. Hwang, "Symbolic Model Checking: $10^{20}$ States and Beyond", *Information and Computation* 98(2):142–170, 1992, [doi:10.1016/0890-5401(92)90017-A](https://doi.org/10.1016/0890-5401(92)90017-A), author's copy at <https://www.cs.cmu.edu/~emc/papers/Papers%20In%20Refereed%20Journals/92_symbolic_1020states_beyond.pdf>, Section 2, p. 145 (canonicity of BDDs), and Section 4, Fig. 2, pp. 149–150 (simultaneous renaming of disjoint tuples of distinct variables on BDDs).
- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slide 34/47 (universality and canonicity of ROBDDs: every switching function has a unique ROBDD).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (renaming distinct state variables to disjoint distinct primed copies).
