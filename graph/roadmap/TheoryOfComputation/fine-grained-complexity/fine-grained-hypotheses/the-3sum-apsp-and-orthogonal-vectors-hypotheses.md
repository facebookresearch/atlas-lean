# The 3SUM, APSP and Orthogonal Vectors hypotheses

The following hypotheses of fine-grained complexity are stated for the word-RAM with $O(\log n)$-bit words, where $n$ is the input size, and each excludes randomized algorithms as well.

- **3SUM.** The 3-SUM problem asks, for a set $S$ of $n$ integers from $\{-n^c, \dots, n^c\}$ with $c$ a constant, whether there are $x, y, z \in S$ with $x + y + z = 0$. The *3-SUM hypothesis* states that 3-SUM on $n$ integers in $\{-n^4, \dots, n^4\}$ cannot be solved in time $O(n^{2 - \varepsilon})$ for any $\varepsilon > 0$.
- **APSP.** The APSP problem asks, for an $n$-node graph with integer edge weights in $\{-M, \dots, M\}$ for some $M = \mathrm{poly}(n)$ and no negative-weight cycle, for the shortest-path distance between every pair of nodes. The *APSP hypothesis* states that for large enough $c$, APSP on $n$-node graphs with edge weights in $\{-n^c, \dots, n^c\}$ and no negative cycles cannot be solved in time $O(n^{3 - \varepsilon})$ for any $\varepsilon > 0$.
- **Orthogonal Vectors.** For a constant $k \ge 2$ and $d = \omega(\log n)$, the $k$-OV problem asks, for sets $A_1, \dots, A_k \subseteq \{0,1\}^d$ of $n$ vectors each, whether there are $a_1 \in A_1, \dots, a_k \in A_k$ with $\sum_{i=1}^{d} \prod_{j=1}^{k} a_j[i] = 0$; OV is the case $k = 2$. The *$k$-OV hypothesis* states that $k$-OV on instances of size $n$ cannot be solved in time $n^{k - \varepsilon} \mathrm{poly}(d)$ for any constant $\varepsilon > 0$.

## Remarks

Alman and Vassilevska Williams claim, in a preprint (arXiv:2610.06783v1, 2026), deterministic algorithms solving 3-SUM on $n$ integers of polynomial size in time $O(n^{1.9992})$ and APSP on directed $n$-vertex graphs with polynomially bounded integer weights in time $O(n^{2.9995})$, and state that these refute the 3-SUM and APSP hypotheses and, using known reductions, their real-valued versions. A Lean 4 formalization (anthropics/formal-math, commit 11b6c7e3, `3sum-apsp/EndStatement.lean`) states, and its repository reports proofs of, for a restricted word RAM (deterministic programs with nine instruction kinds: the constant 1, addition, subtraction and multiplication modulo $2^W$, indirect load and store, a branch on a negative word, accept and reject, with no division, shift or bitwise operation; every word size of at least $b(\lfloor \log_2 n \rfloor + 1)$ bits, for a constant $b$ of the program; integer inputs of absolute value at most $n^\kappa$ for each fixed $\kappa$), that 3-SUM is solved in $O(n^{1.9992})$ steps, the (min,+)-product and APSP in $O(n^{2.99942})$ steps, tripartite Exact Triangle in $O(n^{3-0.0017})$ steps and Zero-Weight $k$-Clique, for each $k \ge 3$, in $O(n^{k-0.0017\lfloor k/3\rfloor})$ steps; it does not formalize the 3-SUM or APSP hypotheses themselves, and it gives no running time for real-valued inputs.

## Depends on

- [The word-RAM model](the-word-ram-model.md)

## Sources

- V. Vassilevska Williams, "On some fine-grained questions in algorithms and complexity", *Proceedings of the ICM 2018*, <http://people.csail.mit.edu/virgi/eccentri.pdf>, Section 2.1 (Hypotheses 2 and 3 with the 3-SUM and APSP problems) and Section 3 (the OV and $k$-OV problems and Hypothesis 4)
- J. Alman and V. Vassilevska Williams, "Truly subquadratic 3SUM and truly subcubic APSP via triangles in sparse lopsided graphs", arXiv:2610.06783v1 (2026), abstract (preprint)
- Lean 4 formalization of arXiv:2610.06783v1, repository anthropics/formal-math, commit 11b6c7e3c927df2658f513b6b68ea7f8929c62c5, `3sum-apsp/EndStatement.lean` (the five statements) and the folder's readme (what is and is not proved), <https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp>
