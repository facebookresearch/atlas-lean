# Freedman–Larsen–Wang: braiding in the SU(2) Chern–Simons modular functor is universal

Freedman, Larsen and Wang proved that the braid group representations of the SU(2) Witten–Chern–Simons modular functor at the fifth root of unity have dense image in the relevant special unitary groups, and deduced that braiding these anyons efficiently simulates the quantum circuit model.

**Theorem (Freedman–Larsen–Wang, 2002).** Work with the $SU(2)$ Witten–Chern–Simons modular functor at $q = e^{2\pi i/5}$ (level $3$, labels $\{0, 1, 2, 3\}$), with every marked point labelled $1$.

(a) *Density.* Let $\rho = \rho_{[3,3]} \oplus \rho_{[4,2]} : B_6 \to U(5) \times U(8)$ be the Jones representation of the braid group $B_6$ at $q = e^{2\pi i/5}$, equivalently the action of $B_6$ on the spaces of the six-punctured disk with boundary label $0$ and $2$. Then the closure of $\rho(B_6)$ contains $SU(5) \times SU(8)$.

(b) *Encoding and gate approximation.* Encode $k$ qubits by $3k$ marked points in disjoint subdisks $D_1, \dots, D_k$, each holding three points, the qubit being the label-$1$ sector $\mathbb{C}^2$ of the subdisk space. There is a constant $C > 0$ such that for every two-qubit unitary $g$ on qubits $i, j$ and every $\varepsilon > 0$ there is a word $b$ of length at most $C\varepsilon^{-2}$ in the generators $\sigma_l^{\pm 1}$ of the braid group acting on the six points of $D_i \cup D_j$, and phases $\omega_0, \omega_2$, with $\|\omega_0 \rho_0(b) - g \oplus \mathrm{id}_1\| + \|\omega_2 \rho_2(b) - g \oplus \mathrm{id}_4\| \le \varepsilon$ in operator norm.

(c) *Universality.* In the error-free model in which braids act exactly on the modular functor, for every problem instance $M$ of length $L$ of a language in $\mathrm{BQP}$ there is a classical $\mathrm{poly}(L)$-time algorithm constructing a braid word of length $\mathrm{poly}(L)$ on $3k = \mathrm{poly}(L)$ strands such that applying it to a standard initial state, then measuring the boundary label of each $D_i$ and reading out the qubits in the computational basis, solves $M$ with probability bounded away from $1/2$ by a constant.

The density statement at other levels (the two-eigenvalue theorem of Freedman, Larsen and Wang for general roots of unity) is a separate result not stated here.

## Expansion

Part (a) is proved by showing that the identity component of the closure of the image is a compact connected group acting irreducibly on each summand, whose derived group must be $SU(5)$ and $SU(8)$ respectively: the eigenvalue structure of the image of a braid generator rules out every other irreducible representation of a simple compact group of these dimensions, and Goursat's lemma excludes a diagonal subgroup of $SU(5) \times SU(8)$. Part (b) then follows from density together with a Solovay–Kitaev-type approximation estimate for words in the generators, with the extra summands $\mathrm{id}_1$ and $\mathrm{id}_4$ accounting for the non-computational label sectors. For (c), each gate of a $\mathrm{BQP}$ circuit with $n$ gates is approximated to operator-norm error below $1/(10n)$, so the composed braid differs from the circuit by less than $0.1$ in operator norm, and the final label and qubit measurements reproduce the circuit's answer up to that error.

Key unstated prerequisites needed before this node is ready for formalization:

- The $SU(2)$ Chern–Simons modular functor at $q = e^{2\pi i/5}$, its gluing axiom, and the identification of its braid group action with the Jones (Temperley–Lieb) representations $\rho_{[3,3]}$ and $\rho_{[4,2]}$.
- Classification of closed connected subgroups of unitary groups acting irreducibly with prescribed generator spectra, and Goursat's lemma.
- Dense generating sets, the Solovay–Kitaev theorem and composition of approximate gates.

## Depends on

- [Dense inverse-closed gate sets and epsilon-nets in SU(d)](../../solovay-kitaev-gate-compilation/dense-gate-sets-and-epsilon-nets.md)
- [Solovay-Kitaev theorem](../../solovay-kitaev-gate-compilation/solovay-kitaev-theorem.md)

## Proof depends on

- [Dense inverse-closed gate sets and epsilon-nets in SU(d)](../../solovay-kitaev-gate-compilation/dense-gate-sets-and-epsilon-nets.md)
- [Solovay-Kitaev theorem](../../solovay-kitaev-gate-compilation/solovay-kitaev-theorem.md)

## Sources

- M. H. Freedman, M. Larsen and Z. Wang, “A modular functor which is universal for quantum computation”, *Communications in Mathematical Physics* 227(3) (2002), 605–622, [doi:10.1007/s002200200645](https://doi.org/10.1007/s002200200645) (Section 2: qubit encoding, Theorem 2.1 for gate approximation and Theorem 2.3 for exact-braiding universality; Section 4, Theorem 4.1, for density at the fifth root of unity).
