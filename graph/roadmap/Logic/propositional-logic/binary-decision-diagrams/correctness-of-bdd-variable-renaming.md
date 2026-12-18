# Correctness of BDD variable renaming

Let $t$ be a [binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/bdd.md) with [evaluation](reduced-ordered-binary-decision-diagrams-canonic/eval.md) $t.\mathrm{eval} : (\mathbb{N} \to \mathrm{Bool}) \to \mathrm{Bool}$, and let $t\langle v \leftarrow w \rangle$ and $\mathrm{rename}(\bar v, \bar w, t)$ be its single-variable substitution and [variable renaming](variable-renaming-of-a-bdd.md). For an assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$, a variable $v \in \mathbb{N}$ and a Boolean $b \in \mathrm{Bool}$, write $\sigma[v \mapsto b]$ for the assignment sending $v$ to $b$ and every $u \ne v$ to $\sigma(u)$.

**Single-variable substitution.** For all $v, w \in \mathbb{N}$:

1. For every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$,

    $$
    \bigl(t\langle v \leftarrow w \rangle\bigr).\mathrm{eval}\,\sigma = t.\mathrm{eval}\bigl(\sigma[v \mapsto \sigma(w)]\bigr).
    $$

2. If $t$ is a [reduced ordered binary decision diagram](reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDD), then $t\langle v \leftarrow w \rangle$ is an ROBDD, and hence is the unique ROBDD with that evaluation.

**Simultaneous list renaming.** Let $\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ be lists of variables of equal length $k \ge 0$ such that $v_1, \dots, v_k$ are pairwise distinct and $\{v_1, \dots, v_k\} \cap \{w_1, \dots, w_k\} = \emptyset$. For any assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$, let $\sigma_{\bar v \leftarrow \bar w}$ be the assignment sending $v_i$ to $\sigma(w_i)$ for each $1 \le i \le k$ and every $u \notin \{v_1, \dots, v_k\}$ to $\sigma(u)$. Then:

1. For every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$,

    $$
    \bigl(\mathrm{rename}(\bar v, \bar w, t)\bigr).\mathrm{eval}\,\sigma = t.\mathrm{eval}\bigl(\sigma_{\bar v \leftarrow \bar w}\bigr).
    $$

2. If $t.\mathrm{eval}$ depends only on $\{v_1, \dots, v_k\}$ (that is, $t.\mathrm{eval}\,\sigma_1 = t.\mathrm{eval}\,\sigma_2$ whenever $\sigma_1$ and $\sigma_2$ agree on $\{v_1, \dots, v_k\}$), then $\bigl(\mathrm{rename}(\bar v, \bar w, t)\bigr).\mathrm{eval}$ depends only on $\{w_1, \dots, w_k\}$.
3. If $t$ is an ROBDD, then $\mathrm{rename}(\bar v, \bar w, t)$ is an ROBDD, and hence is the unique ROBDD with that evaluation.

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
- [Existential quantification of a diagram](restriction-quantification-and-satisfying-paths/exists-var.md)
- [Existential quantification yields an ROBDD](restriction-quantification-and-satisfying-paths/is-robdd-exists-var.md)
- [Reduced ordered diagrams are equal iff they have the same values](reduced-ordered-binary-decision-diagrams-canonic/eq-iff-eval-eq.md)

## Sources

- J. R. Burch, E. M. Clarke, K. L. McMillan, D. L. Dill and L. J. Hwang, "Symbolic Model Checking: $10^{20}$ States and Beyond", *Information and Computation* 98(2):142–170, 1992, [doi:10.1016/0890-5401(92)90017-A](https://doi.org/10.1016/0890-5401(92)90017-A), author's copy at <http://www.cs.cmu.edu/~emc/papers/Papers%20In%20Refereed%20Journals/92_symbolic_1020states_beyond.pdf>, Section 2, p. 145 (substitution via existential quantification and Bryant's canonicity, apply and restriction operations).
- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slides 10/47 (quantification on switching functions) and 34/47 (universality and canonicity of ROBDDs).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (renaming state variables to primed copies).
