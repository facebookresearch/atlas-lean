# Osterwalder–Schrader reconstruction theorem

Schwinger functions obeying the Osterwalder–Schrader axioms (including linear growth) construct a physical Hilbert space, a nonnegative Hamiltonian via the Euclidean semigroup $e^{-tH}$, and a unique relativistic Wightman QFT.

Let $\{S_n\}_{n \ge 0}$ ($S_0 = 1$) be a sequence of Euclidean Schwinger distributions on $\mathbb{R}^d$ ($d \ge 2$) satisfying the Osterwalder–Schrader axioms OS0' (temperedness with linear growth condition), OS1 (Euclidean invariance), OS2 (reflection positivity), OS3 (symmetry), and OS4 (clustering).

**Theorem (Osterwalder–Schrader 1973, 1975).** From $\{S_n\}_{n \ge 0}$ one canonically constructs:

1. **Physical Hilbert space:** Equipping the positive-time test-function space $\mathcal{E}_+ = \bigoplus_{n \ge 0} \mathcal{S}_+(\mathbb{R}^{nd})$ with the positive semidefinite sesquilinear form

$$
\langle \underline{f}, \underline{g} \rangle_{\mathrm{OS}} = \sum_{m, n} S_{m + n}(\Theta f_m \otimes g_n)
$$

and taking the Hilbert-space completion of the quotient $\mathcal{E}_+ / \mathcal{N}$ (where $\mathcal{N}$ is the null space of $\langle \cdot, \cdot \rangle_{\mathrm{OS}}$) produces a separable Hilbert space $\mathcal{H}$ with unit vacuum $\Omega = [1]$.
2. **Contractive semigroup and positive Hamiltonian:** Positive Euclidean time translations $T_t : (x^0, \mathbf{x}) \mapsto (x^0 + t, \mathbf{x})$ ($t \ge 0$) descend to a strongly continuous symmetric contraction semigroup $\{e^{-tH}\}_{t \ge 0}$ on $\mathcal{H}$ whose generator $H$ is a nonnegative self-adjoint Hamiltonian ($H \ge 0$, $H\Omega = 0$).
3. **Wightman analytic continuation:** The Schwinger functions are the Euclidean restrictions of holomorphic functions on the permuted extended tube whose Minkowski boundary values are tempered Wightman distributions $\{W_n\}_{n \ge 0}$ satisfying all Wightman axioms, uniquely determining a relativistic Wightman quantum field theory.

Osterwalder and Schrader (1975) identified a gap in their 1973 derivation from temperedness OS0 alone and introduced the linear growth condition OS0' as a sufficient condition ensuring tempered Minkowski boundary values.

## Depends on

- [Osterwalder–Schrader axioms and reflection positivity](osterwalder-schrader-axioms-and-reflection-positivity.md)
- [Wightman distributions and the reconstruction theorem](wightman-distributions-and-reconstruction-theorem.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Osterwalder–Schrader axioms and reflection positivity](osterwalder-schrader-axioms-and-reflection-positivity.md)
- [Wightman distributions and the reconstruction theorem](wightman-distributions-and-reconstruction-theorem.md)
- [Bargmann–Hall–Wightman analytic continuation theorem](bargmann-hall-wightman-analytic-continuation.md)

## Sources

- K. Osterwalder and R. Schrader, "Axioms for Euclidean Green's functions II", *Communications in Mathematical Physics* 42 (1975), 281–305. https://doi.org/10.1007/BF01608978, §6, Theorem 6.1 (complete proof of the Osterwalder–Schrader reconstruction theorem under OS0'–OS4).
- J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987. https://doi.org/10.1007/978-1-4612-4728-9, Chapter 6, §6.1, Theorem 6.1.3 and Chapter 19, §19.1 (Hilbert-space construction, semigroup $e^{-tH}$, and Wightman reconstruction).
