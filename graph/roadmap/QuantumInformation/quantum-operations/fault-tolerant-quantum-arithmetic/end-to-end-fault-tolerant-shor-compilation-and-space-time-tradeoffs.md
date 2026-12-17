# End-to-end fault-tolerant Shor compilation and optimal space-time tradeoffs

Unifying windowed modular arithmetic, connectivity-constrained routing, biased-noise native Toffoli versus magic-state factory allocation, and non-Clifford lower bounds characterizes the end-to-end physical space-time volume of fault-tolerant $n$-bit integer factoring across 2D planar, multimode, and quantum LDPC architectures.

Consider the end-to-end fault-tolerant compilation of Shor's factoring algorithm (and Ekerå–Håstad discrete-logarithm factoring) for $n$-bit RSA integers $N = pq$ onto noisy quantum hardware with specified physical connectivity graph, gate error profile $(p_X, p_Y, p_Z)$, and target failure probability $\varepsilon \in (0, 1/2)$.

**(Frontier Umbrella Statement).** Optimizing jointly over arithmetic algorithm (carry-ripple, carry-lookahead, windowed QROM, Karatsuba/Schönhage–Strassen multiplication), QEC architecture (isotropic 2D surface code, rectangular $XZZX$/cat code, bias-tailored qLDPC, or multimode memory), and non-Clifford synthesis (magic-state factories vs. bias-preserving native Toffoli gates) determines the minimal physical space-time volume $V_{\mathrm{ST}}(n, \varepsilon)$ and physical-qubit/runtime Pareto frontier for factoring $n$-bit integers (Gidney–Ekerå 2021; Gouzien–Sangouard 2021; Gouzien et al. 2023; Roffe et al. 2023).

## Expansion

The coset encoding, its endpoint behavior under addition of the modulus, and the cost of preparing the encodings of zero and one supply ingredients for the arithmetic analysis. The following steps are still needed:

- **Coset and carry-runway correctness and error budget.** Bound the accumulated approximation error from implementing modular additions with padded coset states. Prove correctness and bound the error of piecewise parallel addition with oblivious carry runways. Quantify the Toffoli-count and workspace overheads separately in terms of the number of pieces $\lceil n/c_{\mathrm{sep}}\rceil$, where $c_{\mathrm{sep}}$ is the runway spacing in bits, including the dependence on logarithmic-in-$n$ padding.
- **Planar, multimode, and qLDPC routing.** Derive explicit space–time overhead bounds for routing windowed modular exponentiation by lattice surgery on a planar nearest-neighbor grid, and comparable bounds for random-access multimode memory and quantum low-density parity-check (qLDPC) architectures.
- **Sub-cubic reversible modular multiplication.** Compare the space–time costs of reversible Karatsuba and FFT-based modular multiplication with schoolbook windowed multiplication, both at finite operand sizes and asymptotically.
- **Exact finite-gate-set factoring.** Connect approximate windowed fault-tolerant Shor circuits to probability-one factoring over a fixed finite gate set. The existing exact factoring result does not establish this connection.

## Depends on


- [Stabilizer-nullity lower bound on non-Clifford $T$-count](stabilizer-nullity-lower-bound-on-non-clifford-t-count.md)
- [Probability-one complete factoring with a fixed finite quantum gate set](../../../ComputerScience/quantum-algorithms/exact-factoring-over-a-fixed-gate-set.md)
- [Windowed modular multiplication and exponentiation](windowed-modular-multiplication-and-exponentiation.md)

## Proof depends on


- [Stabilizer-nullity lower bound on non-Clifford $T$-count](stabilizer-nullity-lower-bound-on-non-clifford-t-count.md)
- [Padded coset encoding of modular residues](padded-coset-encoding.md)
- [Adding the modulus changes only the coset endpoints](coset-shift-endpoints.md)
- [Gate cost of preparing padded coset states for zero and one](coset-basis-state-preparation-cost.md)

## Sources

- C. Gidney and M. Ekerå, *How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits*, Quantum 5 (2021), 433. [https://doi.org/10.22331/q-2021-04-15-433](https://doi.org/10.22331/q-2021-04-15-433)
- É. Gouzien and N. Sangouard, *Factoring 2048-bit RSA Integers in 177 Days with 13 436 Qubits and a Multimode Memory*, Phys. Rev. Lett. 127 (2021), 140503. [https://doi.org/10.1103/PhysRevLett.127.140503](https://doi.org/10.1103/PhysRevLett.127.140503)
- E. Gouzien, D. Ruiz, F.-M. Le Régent, J. Guillaud and N. Sangouard, *Performance Analysis of a Repetition Cat Code Architecture: Computing 256-bit Elliptic Curve Logarithm in 9 Hours with 126 133 Cat Qubits*, Phys. Rev. Lett. 131 (2023), 040602. [https://doi.org/10.1103/PhysRevLett.131.040602](https://doi.org/10.1103/PhysRevLett.131.040602)
- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005. [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005)
