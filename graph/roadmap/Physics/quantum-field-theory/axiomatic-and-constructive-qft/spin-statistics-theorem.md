# Spin–statistics theorem

In a four-dimensional Wightman QFT with positive-definite Hilbert space, an integer-spin field with spacelike anticommutators or a half-integer-spin field with spacelike commutators must annihilate the vacuum and vanish identically.

Let $(\mathcal{H}, U, \Omega, \mathcal{D}, \phi)$ be a Wightman quantum field theory on four-dimensional Minkowski spacetime $\mathbb{R}^{1, 3}$ (with positive-definite Hilbert-space inner product) containing an irreducible spinor field $\phi$ transforming under the representation $D^{(j, k)}$ of $\mathrm{SL}(2, \mathbb{C})$ (with $2j, 2k \in \mathbb{N}_0$). Its spin is integer when $2j + 2k$ is even and half-integer when $2j + 2k$ is odd.

**Theorem (Pauli 1940; Burgoyne 1958; Lüders–Zumino 1958).** Assume that for all Schwartz test functions $f, g \in \mathcal{S}(\mathbb{R}^4)$ with spacelike-separated supports, either:

1. **(Wrong statistics for integer spin):** $2j + 2k$ is even and both $\{\phi_\alpha(f), \phi_\beta(g)\} = 0$ and $\{\phi_\alpha(f), \phi_\beta^*(g)\} = 0$ hold on $\mathcal{D}$; or
2. **(Wrong statistics for half-integer spin):** $2j + 2k$ is odd and both $[\phi_\alpha(f), \phi_\beta(g)] = 0$ and $[\phi_\alpha(f), \phi_\beta^*(g)] = 0$ hold on $\mathcal{D}$.

Then $\phi_\alpha(f)\Omega = 0$ and $\phi_\alpha^*(f)\Omega = 0$ for every $f \in \mathcal{S}(\mathbb{R}^4)$ and every component $\alpha$ (and consequently $\phi \equiv 0$ on $\mathcal{D}$ by the Reeh–Schlieder theorem when $\phi$ satisfies local commutativity/anticommutativity with all fields in the theory).

The proof analytically continues the two-point distribution

$$
W_{\alpha\beta}(x - y) = \langle \Omega, \phi_\alpha(x) \phi_\beta^*(y) \Omega \rangle
$$

to the extended tube $\mathcal{T}_1'$ via Bargmann–Hall–Wightman; applying $-I \in L_+(\mathbb{C})$ gives a factor $(-1)^{2j + 2k}$ that forces $\|\phi_\alpha(f)\Omega\|^2 + \|\phi_\alpha^*(f)\Omega\|^2 = 0$ under wrong statistics.

## Depends on

- [Bargmann–Hall–Wightman analytic continuation theorem](bargmann-hall-wightman-analytic-continuation.md)
- [Gårding–Wightman axioms for relativistic quantum fields](wightman-axioms-for-quantum-fields.md)

## Proof depends on

- [Bargmann–Hall–Wightman analytic continuation theorem](bargmann-hall-wightman-analytic-continuation.md)
- [Reeh–Schlieder theorem on cyclicity and the separating property of the vacuum](reeh-schlieder-theorem.md)

## Sources

- R. F. Streater and A. S. Wightman, *PCT, Spin and Statistics, and All That*, Princeton Landmarks in Mathematics, Princeton University Press, 2000 (orig. 1964). https://doi.org/10.1515/9781400884230, Chapter 4, §4.4, Theorem 4-10 (spin–statistics theorem in Wightman QFT).
- N. Burgoyne, "On the connection of spin with statistics", *Il Nuovo Cimento* 8 (1958), 607–609. https://doi.org/10.1007/BF02828775, Theorem (rigorous proof of the spin–statistics connection from analyticity and positivity).
- G. Lüders and B. Zumino, "Connection between spin and statistics", *Physical Review* 110 (1958), 1450–1453. https://doi.org/10.1103/PhysRev.110.1450, Theorem (general Wightman proof of spin–statistics).
- W. Pauli, "The connection between spin and statistics", *Physical Review* 58 (1940), 716–722. https://doi.org/10.1103/PhysRev.58.716, §§1–3 (original spin–statistics theorem for free relativistic fields).
