# Haag's theorem on the interaction picture

If a relativistic scalar field is unitarily equivalent at time zero to a free field of mass $m > 0$, by a unitary intertwining the Euclidean symmetries, then its Wightman functions up to four points coincide with the free ones (Haag 1955; Hall–Wightman 1957). So no unitary interaction picture can relate a free field to a genuinely interacting one.

**Setting.** Let $m > 0$. For $j = 1, 2$ let $(\mathcal{H}_j, U_j, \Omega_j, \mathcal{D}_j, \phi_j)$ be a [Wightman quantum field theory](../axiomatic-and-constructive-qft/wightman-axioms-for-quantum-fields.md) of one Hermitian scalar field on $\mathbb{R}^{1,3}$, where:

- $\phi_1$ is the **free field of mass $m$**: $\mathcal{H}_1$ is the symmetric Fock space over the [positive-frequency one-particle space](../poincare-representations-and-particles/klein-gordon-positive-frequency-hilbert-space.md) $L^2(\mathbb{R}^3, d^3p/((2\pi)^3 2\omega_p))$, $\omega_p = \sqrt{|\mathbf{p}|^2 + m^2}$, and $\phi_1$ satisfies $(\square + m^2)\phi_1 = 0$ with two-point function $\langle \Omega_1, \phi_1(x) \phi_1(y) \Omega_1 \rangle = \int e^{-ip \cdot (x - y)}\, d^3p/((2\pi)^3 2\omega_p)$, $p^0 = \omega_p$;
- both fields have **sharp-time restrictions** at $t = 0$: for every real $f \in \mathcal{S}(\mathbb{R}^3)$ there are operators $\phi_j(0, f)$ and $\pi_j(0, f) = (\partial_t \phi_j)(0, f)$, defined on a common dense invariant domain, obtained as limits of $\phi_j(\delta_n \otimes f)$ and $-\phi_j(\delta_n' \otimes f)$ for every approximate delta sequence $\delta_n \to \delta$ in time;
- $U_j(a, R)$ ($a \in \mathbb{R}^3$, $R \in \mathrm{SO}(3)$) denotes the restriction of $U_j$ to the Euclidean group of $\mathbb{R}^3$ acting at time zero.

Assume there is a unitary $V : \mathcal{H}_1 \to \mathcal{H}_2$ such that, for every real $f \in \mathcal{S}(\mathbb{R}^3)$ and every Euclidean motion $(a, R)$,

$$
V \phi_1(0, f) V^{-1} = \phi_2(0, f), \qquad V \pi_1(0, f) V^{-1} = \pi_2(0, f), \qquad V U_1(a, R) V^{-1} = U_2(a, R).
$$

**Theorem (Haag 1955; Hall–Wightman 1957).** Under these assumptions:

1. $V \Omega_1 = c\, \Omega_2$ for some $c \in \mathbb{C}$ with $|c| = 1$;
2. the Wightman functions $\mathcal{W}^{(j)}_n(x_1, \dots, x_n) = \langle \Omega_j, \phi_j(x_1) \cdots \phi_j(x_n) \Omega_j \rangle$ agree for $n \le 4$: $\mathcal{W}^{(2)}_n = \mathcal{W}^{(1)}_n$ as tempered distributions on $(\mathbb{R}^{1,3})^n$, for $n = 1, 2, 3, 4$.

In particular the two-point function of $\phi_2$ is the free two-point function of mass $m$ and its four-point function is the free (Gaussian) one, given by the sum over the three pairings of free two-point functions. Hence, if the two-point or four-point function of $\phi_2$ differs from the free one, no unitary $V$ as above exists: the interaction picture, which posits such a $V$ between the free and the interacting field at a fixed time, is not available in that theory.

## Depends on

- [Gårding–Wightman axioms for relativistic quantum fields](../axiomatic-and-constructive-qft/wightman-axioms-for-quantum-fields.md)
- [Klein–Gordon inner product and the positive-frequency Hilbert space](../poincare-representations-and-particles/klein-gordon-positive-frequency-hilbert-space.md)

## Proof depends on

- [Gårding–Wightman axioms for relativistic quantum fields](../axiomatic-and-constructive-qft/wightman-axioms-for-quantum-fields.md)
- [Klein–Gordon inner product and the positive-frequency Hilbert space](../poincare-representations-and-particles/klein-gordon-positive-frequency-hilbert-space.md)
- [Wightman distributions and the reconstruction theorem](../axiomatic-and-constructive-qft/wightman-distributions-and-reconstruction-theorem.md)
- [Bargmann–Hall–Wightman analytic continuation theorem](../axiomatic-and-constructive-qft/bargmann-hall-wightman-analytic-continuation.md)

## Expansion

A good breakdown separates:

- the free scalar Wightman field of mass $m$ on the Fock space over the positive-frequency one-particle space, with its sharp-time fields and the canonical commutation relations they satisfy;
- uniqueness of the Euclidean-invariant vector: in a Wightman theory, a vector invariant under all spatial translations is a multiple of the vacuum, which gives item 1;
- equality of the equal-time vacuum expectation values $\langle \Omega_j, \phi_j(0, \mathbf{x}_1) \cdots \phi_j(0, \mathbf{x}_n) \Omega_j \rangle$ for all $n$, transported by $V$;
- the Hall–Wightman argument: for $n \le 4$ the analytic continuations of the Wightman functions (Bargmann–Hall–Wightman) are determined by their values at real equal-time Jost points, because the complex Lorentz invariants of up to four points can be reached from configurations at equal time; this fails for $n \ge 5$.

The missing prerequisites are the free scalar Wightman field with sharp-time restrictions, uniqueness of the spatially translation-invariant vector, and the Hall–Wightman analysis of invariant analytic functions of up to four points.

## Sources

- R. Haag, "On quantum field theories", *Det Kongelige Danske Videnskabernes Selskab, Matematisk-fysiske Meddelelser* 29, no. 12 (1955).
- D. Hall and A. S. Wightman, "A theorem on invariant analytic functions with applications to relativistic quantum field theory", *Det Kongelige Danske Videnskabernes Selskab, Matematisk-fysiske Meddelelser* 31, no. 5 (1957).
- R. F. Streater and A. S. Wightman, *PCT, Spin and Statistics, and All That*, Princeton Landmarks in Mathematics, Princeton University Press, 2000 (orig. 1964). https://doi.org/10.1515/9781400884230, Chapter 4 (Haag's theorem and its generalizations).
- R. Haag, *Local Quantum Physics: Fields, Particles, Algebras*, 2nd ed., Springer, 1996. https://doi.org/10.1007/978-3-642-61458-3, Chapter II (the interaction picture and Haag's theorem).
