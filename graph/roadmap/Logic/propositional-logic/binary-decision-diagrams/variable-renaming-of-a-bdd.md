# Variable renaming of a binary decision diagram

Let $v, w \in \mathbb{N}$ be variables for [binary decision diagrams](reduced-ordered-binary-decision-diagrams-canonic/bdd.md) in tree form. Write

$$
\mathrm{var}(v) = \mathrm{node}\bigl(v,\, \mathrm{leaf}(\mathrm{false}),\, \mathrm{leaf}(\mathrm{true})\bigr)
$$

for the single-variable diagram testing $v$, and define the bi-implication diagram

$$
\mathrm{iff}(v, w) = \mathrm{apply}\bigl(\leftrightarrow,\, \mathrm{var}(v),\, \mathrm{var}(w)\bigr)
$$

using [Bryant's apply operation](reduced-ordered-binary-decision-diagrams-canonic/apply.md), where $a \leftrightarrow b$ is the Boolean operation returning $\mathrm{true}$ when $a = b$ and $\mathrm{false}$ otherwise.

For a binary decision diagram $t$ and variables $v, w \in \mathbb{N}$, the *single-variable substitution* $t\langle v \leftarrow w \rangle$ replacing $v$ by $w$ in $t$ is defined by

$$
t\langle v \leftarrow w \rangle =
\begin{cases}
t & \text{if } v = w, \\
\mathrm{existsVar}\bigl(v,\, \mathrm{apply}(\wedge,\, \mathrm{iff}(v, w),\, t)\bigr) & \text{if } v \ne w,
\end{cases}
$$

where $\mathrm{existsVar}$ is [existential quantification of a diagram](restriction-quantification-and-satisfying-paths/exists-var.md) over one variable.

For two lists of variables $\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ of equal length $k \ge 0$ and a binary decision diagram $t$, the *variable renaming* $\mathrm{rename}(\bar v, \bar w, t)$ is defined recursively on the length $k$:

- for $k = 0$ (empty lists), $\mathrm{rename}((), (), t) = t$;
- for $k \ge 1$,

    $$
    \mathrm{rename}\bigl((v_1, \dots, v_k),\, (w_1, \dots, w_k),\, t\bigr) = \mathrm{rename}\bigl((v_2, \dots, v_k),\, (w_2, \dots, w_k),\, t\langle v_1 \leftarrow w_1 \rangle\bigr).
    $$

## Remarks

The source's claims beyond the statement above. Burch, Clarke, McMillan, Dill and Hwang (Section 2, p. 145) note that more efficient algorithms exist for quantifying over several variables or performing multiple renamings simultaneously, where efficiency depends on the variable ordering matching on both sides of the substitution.

## Depends on

- [Binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md)
- [Bryant's apply operation](reduced-ordered-binary-decision-diagrams-canonic/apply.md)
- [Existential quantification of a diagram](restriction-quantification-and-satisfying-paths/exists-var.md)

## Proof depends on

None.

## Sources

- J. R. Burch, E. M. Clarke, K. L. McMillan, D. L. Dill and L. J. Hwang, "Symbolic Model Checking: $10^{20}$ States and Beyond", *Information and Computation* 98(2):142–170, 1992, [doi:10.1016/0890-5401(92)90017-A](https://doi.org/10.1016/0890-5401(92)90017-A), author's copy at <http://www.cs.cmu.edu/~emc/papers/Papers%20In%20Refereed%20Journals/92_symbolic_1020states_beyond.pdf>, Section 2, p. 145 (substitution $f\langle v \leftarrow w \rangle = \exists v[(v \leftrightarrow w) \wedge f]$; the case $v = w$ is separated here so that self-substitution is the identity, and list renaming iterates single-variable substitution).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (renaming state variables $x_i$ into their primed copies $x'_i$).
