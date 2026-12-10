# GR(1) nested fixpoint

Let $p_1, \dots, p_m$ and $q_1, \dots, q_n$ be sets of states of a
game structure. The GR(1) nested fixpoint is the set of states

$$\nu Z.\, \bigcap_{j=1}^{n} \mu Y.\, \bigcup_{i=1}^{m} \nu X.\, \bigl((q_j \cap
\mathrm{Cpre}(Z)) \cup \mathrm{Cpre}(Y) \cup (p_i^{c} \cap \mathrm{Cpre}(X))\bigr),$$

where $\mathrm{Cpre}$ is the controllable predecessor, $\mu$ and $\nu$ are the least and greatest
fixed points of monotone maps on sets of states, and $p_i^{c}$ is the complement of $p_i$.

In the source, the game structure is finite, and $\mu$ and $\nu$ are the limits of the iterations
from the empty set and from the set of all states.

## Sources

- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors' preprint of 25 May 2011 (the version read): Section 3.2. Its Equation (3) is the vector form, with variables $Z_1, \dots, Z_n$ and $q_j \cap \mathrm{Cpre}(Z_{j \oplus 1})$ in place of $q_j \cap \mathrm{Cpre}(Z)$; the form with a single variable $Z$ is the translation that its footnote 5 gives, and its Figure 1 iterates a single set variable $Z$.
