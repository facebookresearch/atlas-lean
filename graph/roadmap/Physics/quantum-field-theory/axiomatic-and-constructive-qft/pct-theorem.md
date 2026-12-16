# PCT theorem in axiomatic quantum field theory

In every four-dimensional Wightman quantum field theory obeying weak local commutativity, there is a unique antiunitary PCT operator $\Theta$ fixing the vacuum and implementing spacetime reflection and charge conjugation.

Let $(\mathcal{H}, U, \Omega, \mathcal{D}, \{\phi_\alpha\})$ be a Wightman quantum field theory on four-dimensional Minkowski spacetime $\mathbb{R}^{1, 3}$ whose fields transform in irreducible spinor representations $D^{(j, k)}$ of $\mathrm{SL}(2, \mathbb{C})$ (with $2j + 2k$ even for integer spin and odd for half-integer spin). **Weak local commutativity** (WLC) is the condition that for every real Jost point $(x_1 - x_2, \dots, x_{n-1} - x_n)$ (so every convex combination of differences is spacelike),

$$
\langle \Omega, \phi_{\alpha_1}(x_1) \cdots \phi_{\alpha_n}(x_n) \Omega \rangle = i^{F} (-1)^{J} \langle \Omega, \phi_{\alpha_n}(x_n) \cdots \phi_{\alpha_1}(x_1) \Omega \rangle,
$$

where $F$ is the number of half-integer-spin fields in the product and $J$ is the total number of dotted spinor indices (a strictly weaker requirement than full microcausality).

**Theorem (Jost 1957; Pauli–Lüders PCT theorem).** In a four-dimensional Wightman quantum field theory, weak local commutativity holds if and only if there exists an antiunitary operator $\Theta : \mathcal{H} \to \mathcal{H}$ with $\Theta \Omega = \Omega$ and $\Theta U(a, A) \Theta^{-1} = U(-a, A)$ such that for every field component $\phi_\alpha$ transforming in $D^{(j, k)}$ and every $f \in \mathcal{S}(\mathbb{R}^4)$,

$$
\Theta \phi_\alpha(f) \Theta^{-1} = (-1)^{2k}\, i^F\, \phi_\alpha^*(f_{\mathrm{PT}})
$$

on $\mathcal{D}$, where $f_{\mathrm{PT}}(x) = \overline{f(-x)}$ and $F = 1$ for half-integer spin ($2j + 2k$ odd) and $F = 0$ for integer spin ($2j + 2k$ even). For a Hermitian scalar field ($j = k = 0$), this simplifies to $\Theta \phi(f) \Theta^{-1} = \phi(f_{\mathrm{PT}})$.

The proof combines the Bargmann–Hall–Wightman analytic continuation (using $-I \in L_+(\mathbb{C})$ in dimension $4$), the real-analyticity at Jost points, and the Wightman reconstruction uniqueness theorem.

## Depends on

- [Wightman distributions and the reconstruction theorem](wightman-distributions-and-reconstruction-theorem.md)
- [Bargmann–Hall–Wightman analytic continuation theorem](bargmann-hall-wightman-analytic-continuation.md)

## Proof depends on

- [Bargmann–Hall–Wightman analytic continuation theorem](bargmann-hall-wightman-analytic-continuation.md)
- [Wightman distributions and the reconstruction theorem](wightman-distributions-and-reconstruction-theorem.md)

## Sources

- R. Jost, "Eine Bemerkung zum CTP Theorem", *Helvetica Physica Acta* 30 (1957), 409–416. https://doi.org/10.5169/seals-112824, Theorem (equivalence of weak local commutativity and PCT symmetry).
- R. F. Streater and A. S. Wightman, *PCT, Spin and Statistics, and All That*, Princeton Landmarks in Mathematics, Princeton University Press, 2000 (orig. 1964). https://doi.org/10.1515/9781400884230, Chapter 4, §4.3, Theorem 4-6 (the PCT theorem in Wightman QFT).
