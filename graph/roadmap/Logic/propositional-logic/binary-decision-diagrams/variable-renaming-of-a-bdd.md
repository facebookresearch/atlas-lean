# Variable renaming of a binary decision diagram

Let $v, w \in \mathbb{N}$ be variables for [binary decision diagrams](reduced-ordered-binary-decision-diagrams-canonic/bdd.md) in tree form, and write

$$
\mathrm{var}(w) = \mathrm{node}\bigl(w,\, \mathrm{leaf}(\mathrm{false}),\, \mathrm{leaf}(\mathrm{true})\bigr)
$$

for the single-variable diagram testing $w$. For a binary decision diagram $t$, the *single-variable substitution* $t[w / v]$ replacing $v$ by $w$ in $t$ is defined by Bryant's functional-composition formula using [restriction](restriction-quantification-and-satisfying-paths/restrict.md) and [Bryant's apply operation](reduced-ordered-binary-decision-diagrams-canonic/apply.md):

$$
t[w / v] = \mathrm{apply}\Bigl(\vee,\, \mathrm{apply}\bigl(\wedge,\, \mathrm{var}(w),\, t[v := \mathrm{true}]\bigr),\, \mathrm{apply}\bigl((a, b) \mapsto \neg a \wedge b,\, \mathrm{var}(w),\, t[v := \mathrm{false}]\bigr)\Bigr).
$$

For two disjoint lists of variables $\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ of equal length $k \ge 0$ whose $2k$ entries are pairwise distinct, and an assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$, let $\sigma_{\bar v \leftarrow \bar w}$ be the assignment sending $v_i$ to $\sigma(w_i)$ for each $1 \le i \le k$ and every $u \notin \{v_1, \dots, v_k\}$ to $\sigma(u)$. Given a binary decision diagram $t$ whose [evaluation](reduced-ordered-binary-decision-diagrams-canonic/eval.md) $t.\mathrm{eval}$ depends only on $\{v_1, \dots, v_k\}$, the *simultaneously renamed switching function* $t_{\bar v \to \bar w} : (\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}$ is defined by

$$
t_{\bar v \to \bar w}(\sigma) = t.\mathrm{eval}\bigl(\sigma_{\bar v \leftarrow \bar w}\bigr).
$$

The *simultaneous variable renaming* $\mathrm{rename}(\bar v, \bar w, t)$ denotes a [reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDD) whose evaluation equals $t_{\bar v \to \bar w}$.

## Remarks

The source's claims beyond the statement above. Bryant (1986, Section IV-E, pp. 685–686; 1992, Section 3.3, p. 15) notes that implementing composition in a single traversal via the ternary if-then-else operation improves worst-case time complexity over two restrictions and three binary apply calls, and that syntactic vertex replacement applies without reduction when the variable ordering is preserved. Burch, Clarke, McMillan, Dill and Hwang (Section 2, p. 145) express substitution via existential quantification as $f\langle v \leftarrow w \rangle = \exists v\,[(v \leftrightarrow w) \wedge f]$ and note that more efficient algorithms exist for simultaneous quantification or multiple renamings when the variable order matches on both sides of the substitution.

## Depends on

- [Binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md)
- [Evaluation of a binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/eval.md)
- [Reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md)
- [Bryant's apply operation](reduced-ordered-binary-decision-diagrams-canonic/apply.md)
- [Restriction of a binary decision diagram](restriction-quantification-and-satisfying-paths/restrict.md)

## Proof depends on

None.

## Sources

- R. E. Bryant, "Graph-Based Algorithms for Boolean Function Manipulation", *IEEE Transactions on Computers* C-35(8):677–691, 1986, [doi:10.1109/TC.1986.1676819](https://doi.org/10.1109/TC.1986.1676819), published copy at <https://www.cs.princeton.edu/~zkincaid/courses/fall18/readings/Bryant-bdds.pdf>, Section IV-E, eq. (2), pp. 685–686 (functional composition $f_1|_{x_i = f_2} = f_2 \cdot f_1|_{x_i = 1} + (\neg f_2) \cdot f_1|_{x_i = 0}$ via restriction and `Apply`).
- R. E. Bryant, "Symbolic Boolean Manipulation with Ordered Binary-Decision Diagrams", *ACM Computing Surveys* 24(3):293–318, 1992, [doi:10.1145/136035.136043](https://doi.org/10.1145/136035.136043), author's June 1992 copy at <https://www.cs.ubc.ca/~ajh/courses/cpsc513/bryant-bdd-acmcs92.pdf>, Section 2, p. 10, and Section 3.3, p. 15 (composition via two restrictions and three calls to `APPLY`).
- J. R. Burch, E. M. Clarke, K. L. McMillan, D. L. Dill and L. J. Hwang, "Symbolic Model Checking: $10^{20}$ States and Beyond", *Information and Computation* 98(2):142–170, 1992, [doi:10.1016/0890-5401(92)90017-A](https://doi.org/10.1016/0890-5401(92)90017-A), author's copy at <https://www.cs.cmu.edu/~emc/papers/Papers%20In%20Refereed%20Journals/92_symbolic_1020states_beyond.pdf>, Section 2, p. 145 (substitution and multiple renamings), and Section 4, Fig. 2, pp. 149–150 (simultaneous renaming between disjoint tuples of distinct variables).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (renaming distinct state variables $x_i$ into disjoint distinct primed copies $x'_i$).
