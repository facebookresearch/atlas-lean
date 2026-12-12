# Beigel–Tarui: ACC⁰ circuits collapse to depth-two symmetric circuits

Beigel and Tarui showed that every constant-depth circuit with modular counting gates is equivalent to a symmetric function of quasipolynomially many small conjunctions of input literals.

**Theorem (Beigel–Tarui, 1994).** Size convention: a circuit on $n$ inputs has size $s$ if it has $s$ gates, and we assume $s \ge \max(n, 2)$; logarithms are base $2$. For every constant depth $d \ge 1$ and modulus $m \ge 2$ there is a constant $c = c(d, m)$ such that every circuit of depth $d$ and size $s$ with unbounded fan-in $\wedge$, $\vee$, $\neg$ and $\mathrm{MOD}_m$ gates computes the same Boolean function as a circuit $g(t_1, \ldots, t_N)$ where $N \le 2^{(\log s)^{c}}$, each $t_j$ is a conjunction of at most $(\log s)^{c}$ input literals, and $g$ is a symmetric Boolean function of $N$ bits (its value depends only on $t_1 + \cdots + t_N$). In particular $\mathrm{ACC}^0$ is contained in the class of quasipolynomial-size $\mathrm{SYM} \circ \mathrm{AND}$ circuits with polylogarithmic bottom fan-in.

## Expansion

Replace each $\wedge$ and $\vee$ gate by a probabilistic polynomial of polylogarithmic degree over $\mathbb{Z}_m$-related rings, using random subsets (Valiant–Vazirani/Razborov style), and handle $\mathrm{MOD}_m$ gates through Toda's modulus-amplifying polynomials, which convert a value modulo a prime power into a value modulo a much larger power. Composing these representations along the circuit yields a distribution over integer polynomials of polylogarithmic degree whose value modulo a suitable modulus determines the circuit output with high probability; derandomizing the choice by summing over a polynomial-size sample space, and applying a symmetric function to the resulting sum of monomials, gives the depth-two form with the stated parameters.

Key unstated prerequisites needed before this node is ready for formalization:

- Probabilistic polynomials for $\wedge$ and $\vee$ gates of polylogarithmic degree.
- Toda's modulus-amplifying polynomials.
- Symmetric functions of sums of monomials as a circuit class ($\mathrm{SYM}^+$).

## Depends on

- [The class $\mathsf{ACC}^0$](../../complexity-classes/time-and-space-complexity-classes/acc0.md)

## Proof depends on

- [The class $\mathsf{ACC}^0$](../../complexity-classes/time-and-space-complexity-classes/acc0.md)

## Sources

- R. Beigel and J. Tarui, "On ACC", Computational Complexity 4(4) (1994), 350–366, [doi:10.1007/BF01263423](https://doi.org/10.1007/BF01263423) (main theorem).
