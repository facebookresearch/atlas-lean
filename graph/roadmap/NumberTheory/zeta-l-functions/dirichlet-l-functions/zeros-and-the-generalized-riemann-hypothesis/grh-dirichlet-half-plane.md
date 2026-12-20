# Generalized Riemann hypothesis for Dirichlet L-functions, half-plane form

The statement that, for every $q \ge 1$ and every Dirichlet character $\chi$ modulo $q$, primitive or not,
$L(s, \chi) \ne 0$ for every complex number $s$ with $\operatorname{Re} s > 1/2$, except at
$s = 1$ when $\chi$ is principal, where $L(s, \chi)$ has a pole.

Here $L(s, \chi)$ is the meromorphic continuation of $\sum_{n \ge 1} \chi(n) n^{-s}$; it is entire
unless $\chi$ is principal. For the trivial character modulo $1$ it is the Riemann zeta function.

The statement follows from its case of primitive characters. A character $\chi$ modulo $q$ is induced by a primitive character $\chi^*$ modulo the conductor
$q^*$ of $\chi$, a divisor of $q$, and

$$
L(s, \chi) = L(s, \chi^*) \prod_{p \mid q} \bigl(1 - \chi^*(p) p^{-s}\bigr),
$$

where no factor of the finite product vanishes when $\operatorname{Re} s > 0$.

## Remarks

**The source's claims beyond the statement above.** Bombieri (2006, p. 108): many mathematicians regard the Riemann hypothesis, together with its generalisation to broad families of L-functions, as probably the central unsolved question of pure mathematics now. In an untitled, undated announcement (unrefereed; PDF created 20 November 2026), Levent Alpöge says he believes that, working together with Claude, he has proved the Riemann Hypothesis, and states that the method readily reaches much further, settling the Generalized Riemann Hypothesis, as it is called. He adds that he chose to present Lean alone. Andrew Sutherland's record "Verification files for the Lean proof of the Riemann Hypothesis" (page last updated 27 November 2026) lists, among five theorems copied without change from the challenge file (whose only import is Mathlib), `LFunction_eq_zero_re_of_isPrimitive`, the customary form of the Generalized Riemann Hypothesis for Dirichlet L-functions, and adds that GRH there refers to Dirichlet L-functions, for every modulus and every character, the checked statements including neither Dedekind zeta functions nor Hecke L-functions nor general automorphic L-functions.

## Proof depends on

- [Primitive Dirichlet L-functions have no zero of real part greater than 1/2](primitive-dirichlet-l-functions-zero-free-half-plane.md)

## Sources

- T. Tao, *254A, Notes 2: Complex-analytic multiplicative number theory* (2014), Conjecture 47 (generalised Riemann hypothesis: every zero of $L(\cdot, \chi)$, continued to $\operatorname{Re} s > 0$, has real part at most $1/2$), and equation (46) and Exercise 52 for the comparison of a character with its primitive inducing character, <https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/>.
- E. Bombieri, The Riemann Hypothesis, in The Millennium Prize Problems (J. Carlson, A. Jaffe and A. Wiles, eds.), Clay Mathematics Institute and American Mathematical Society, 2006, §1, p. 108, quoted from the Clay Mathematics Institute's PDF of the book, https://www.claymath.org/library/monographs/MPPc.pdf.
- L. Alpöge, untitled, undated announcement (unrefereed), [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf), archived at [web.archive.org/web/20261120141958/…/remark.pdf](https://web.archive.org/web/20261120141958/https://alpo.ge/remark.pdf) (PDF created 20 November 2026; SHA-256 3fc97784b71ddd44ff8aa0a177e99622a1c61b13cfa843a0989ee4a7a0cfeb8d).
- A. Sutherland, Verification files for the Lean proof of the Riemann Hypothesis, https://math.mit.edu/~drew/grh/, page last updated 2026-11-27 17:27 UTC (challenge export sha256 bd484ac9886a96f26b1d9a7a59ebd45b7a70d102c015d4f31f9302bbdd6ab2b9), archived at https://web.archive.org/web/20261128173007/https://math.mit.edu/~drew/grh/.
