# Relaxation and thermalization of one-dimensional translation-invariant quantum chains are undecidable

For a fixed product initial state and a fixed single-site observable, no algorithm decides, from a shift-invariant nearest-neighbor Hamiltonian on a chain, whether the long-time average of the observable in the thermodynamic limit is close to a given value, or to its thermal equilibrium value.

**Setting.** Consider a chain of $L$ sites with periodic boundary conditions, each carrying a $d$-dimensional Hilbert space $\mathcal{H}$, where $d\ge d_0$ for relaxation and $d\ge d_0+5$ for thermalization, $d_0$ being a fixed number that the source constructs. A *shift-invariant nearest-neighbor Hamiltonian* is $H = \sum_i h_{i,i+1}$, determined by one $d^2 \times d^2$ Hermitian matrix $h$; as an input, $h$ is given by a finite bit string from which every entry of $h$, in the standard basis, can be computed to any prescribed accuracy (rational entries are not required). Fix two orthogonal single-site states $|\phi_0\rangle, |\phi_1\rangle$ with computable entries, the initial state $|\psi_0^L\rangle = |\phi_0\rangle \otimes |\phi_1\rangle \otimes \cdots \otimes |\phi_1\rangle$, and the observable $\mathcal{A}_L = \frac{1}{L}\sum_{i=1}^{L} A_i$ for a single-site operator $A$ with computable entries. Computability of $A$ and of the initial state is a hypothesis of the source even though neither is an input (Supplementary Note, Section 4, footnotes 6 and 8): with a noncomputable entry, $A$ can meet the other hypotheses below and still fall outside the theorem. With $|\psi(t)\rangle$ the state evolved by $H$ from $|\psi_0^L\rangle$, define the long-time average and its thermodynamic limit (time limit first)

$$
\overline{A}_L = \lim_{T \to \infty} \frac{1}{T} \int_0^T \langle \psi(t) | \mathcal{A}_L | \psi(t) \rangle \, dt, \qquad \overline{A} = \lim_{L \to \infty} \overline{A}_L ,
$$

and the equilibrium value $\mathcal{A}^{\mathrm{MC}} = \lim_{L\to\infty} \operatorname{Tr}[\mathcal{A}_L \rho^{\mathrm{MC}}_L]$ with $\rho^{\mathrm{MC}}_L$ the microcanonical state at the energy $\langle\psi_0^L|H|\psi_0^L\rangle$ of the initial state.

**Theorem (Shiraishi–Matsumoto).**

1. *Relaxation.* Fix a local dimension $d\ge d_0$. Let $|\phi_0\rangle, |\phi_1\rangle$ and $A$ be given, with some state $|\phi_2\rangle$ orthogonal to both such that $\langle \phi_2 | A | \phi_2 \rangle \ne \langle \phi_1 | A | \phi_1 \rangle$, and fix $M > 1$, which may be arbitrarily large. Then there are errors $0 < \varepsilon_1 < \varepsilon_2 = M \varepsilon_1$ and a value $A^*$ such that, under the promise that either $|\overline{A} - A^*| < \varepsilon_1$ or $|\overline{A} - A^*| > \varepsilon_2$, deciding which holds for a given shift-invariant nearest-neighbor Hamiltonian $H$ is undecidable (Theorem 1 of the source).
2. *Thermalization.* Fix a local dimension $d\ge d_0+5$. Under the analogous hypotheses, with states $|\phi_2\rangle, |\phi_3\rangle$ orthogonal to $|\phi_0\rangle, |\phi_1\rangle, A|\phi_0\rangle, A|\phi_1\rangle$ whose expectation values of $A$ lie above and below the range of $A$ on the span of $|\phi_0\rangle, |\phi_1\rangle$, and for every fixed $M > 1$, there are errors $0 < \varepsilon_1 < \varepsilon_2 = M \varepsilon_1$ such that, under the promise that either $|\overline{A} - \mathcal{A}^{\mathrm{MC}}| < \varepsilon_1$ or $|\overline{A} - \mathcal{A}^{\mathrm{MC}}| > \varepsilon_2$, deciding which holds for a given $H$ is undecidable (Theorem 2).

The input is the Hamiltonian alone; the initial state and the observable are fixed. The condition $\varepsilon_1 < \varepsilon_2$, that is $M > 1$, keeps the two alternatives of each promise disjoint; the source states it in the setup before Theorem 1 and notes that the ratio $M$ can be arbitrarily large. The number $d_0$ is fixed by the construction; the Supplementary Note estimates $d_0\simeq120$ (its Section 10.5).

## Depends on

- [Expectation value of an observable](../../postulates-of-finite-dimensional-quantum-mechani/expectation-value.md)
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Polynomial-time reduction between promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/local-hamiltonian-problem/promise-reduces.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [A finite reversible computation path carries a hopping Hamiltonian](reversible-computation-path-hamiltonian.md)
- [Binary-word weights concentrate at the encoded frequency](binary-input-frequency-concentration.md)

## Expansion

The reduction requires the existence of a fixed universal reversible Turing machine and an effective encoding that reduces ordinary machine halting to halting on inputs of that fixed machine. The classical construction must reversibly decode an input, simulate the machine, and change the output cells only after halting. The concentration result gives the input-frequency estimate at the shrinking tolerance in equation (11), but not the stopping-marker analysis or the complete decoder and simulator. The quantum construction uses hopping along each finite computation path; it also needs the local encoding on the periodic chain and estimates for the superposition of input branches in the time-first thermodynamic limit.

The remaining key bound is Lemma 1 of the Supplementary Note, equations (S.9)–(S.10). For an orthonormal site basis with $\langle e_1|A|e_1\rangle=0<\langle e_2|A|e_2\rangle$ and each $\eta>0$, the construction gives a shift-invariant nearest-neighbor Hamiltonian $H$ and unitaries $V_u$ fixing $|e_0\rangle$. From $(V_u|e_0\rangle)\otimes(V_u|e_1\rangle)^{\otimes(L-1)}$, the time-first thermodynamic averages for both $A$ and $V_uAV_u^\dagger$ must be at least $(\tfrac14-\eta)\langle e_2|A|e_2\rangle$ on halting inputs and at most $\eta$ otherwise.

The relaxation reduction also requires the conjugation in equations (S.15)–(S.17): with $V=V_u^{\otimes L}$, the average for the fixed observable $A$ under $V^\dagger HV$ from $|\psi_0^L\rangle$ equals the average for $V_uAV_u^\dagger$ under $H$ from $V|\psi_0^L\rangle$. Thus it is the bound for the conjugated observable that supplies the gap with only the Hamiltonian varying. For thermalization, the modified output procedure and basis choice must make the halting average agree, to the required accuracy, with the microcanonical value of the resulting Hamiltonian at the initial state's energy (Supplementary Note, Section 11.3).

## Sources

- N. Shiraishi and K. Matsumoto, "Undecidability in quantum thermalization", Nature Communications 12 (2021), article 5084, https://doi.org/10.1038/s41467-021-25053-0; read in arXiv:2012.13889v2 (Theorems 1 and 2 and the setup preceding them, including the condition $0 < \varepsilon_1 < \varepsilon_2$, and the Lemma and proof outline after them, of arXiv:2012.13889v2), together with the Supplementary Note published with the article, <https://static-content.springer.com/esm/art%3A10.1038%2Fs41467-021-25053-0/MediaObjects/41467_2021_25053_MOESM1_ESM.pdf>, whose numbering is used for the points it adds: Section 4 with footnotes 6 and 8 (computable inputs, observable and state), Theorem 1b (the article's Theorem 1) and Theorem 2 with the bounds $d\ge d_0$ and $d\ge d_0+5$, Lemma 1 with eqs. (S.9)–(S.10), the microcanonical energy in Section 2, the proof of Theorem 1b in Section 5, eqs. (S.15)–(S.17), and Sections 10.5 and 11.3.
