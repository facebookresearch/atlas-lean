# GR(1) condition on a sequence of states

Let $p_1, \dots, p_m$ (the assumptions) and
$q_1, \dots, q_n$ (the guarantees) be sets of states. An infinite sequence of states
$s_0, s_1, \dots$ satisfies the GR(1) condition
$\bigwedge_{i} \mathbf{GF}\, p_i \to \bigwedge_{j} \mathbf{GF}\, q_j$ when, if every $p_i$
contains $s_k$ for infinitely many $k$, then every $q_j$ contains $s_k$ for infinitely many $k$.

In the source, the $p_i$ and $q_j$ are Boolean formulas $J^e_i$ and $J^s_j$ over the variables of a
finite game structure, that is, sets of its states; here the states form any set, and the $p_i$
and $q_j$ are any sets of states.

## Sources

- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors' preprint of 25 May 2011 (the version read): Section 3.2.
