# Childs: continuous-time quantum walk is universal for quantum computation

Childs showed that any quantum circuit can be simulated by a continuous-time quantum walk on an unweighted graph of maximum degree three, by scattering wave packets through gadget subgraphs; the graph is exponentially large in the number of qubits but has a succinct, efficiently computable description.

**Theorem (Childs, 2009).** Fix the gate set consisting of CNOT, the phase gate $\mathrm{diag}(1, e^{i\pi/4})$ and the basis-changing single-qubit gate of the paper, a universal gate set (the two single-qubit gates generate a dense subset of $SU(2)$). For every bounded-error quantum decision circuit $C$ on $n \ge 1$ qubits with $m \ge 1$ gates from this set implementing a unitary $U$ (and any constant decision-error tolerance after standard circuit amplification), the paper constructs an unweighted graph $\Gamma_C$ of maximum degree $3$ with the following properties.

(a) *Size and description.* $\Gamma_C$ contains one input wire and one output wire for each computational basis state $s \in \{0,1\}^n$, together with gate, momentum-filter and momentum-separation widgets whose combined effective scattering length at momentum $k = -\pi/4$ is $\ell_{\mathrm{eff}} = O(m)$; a CNOT widget is repeated $2^{n-2}$ times and a single-qubit widget $2^{n-1}$ times. Choosing the start distance $x = \Theta(m^4)$ and the designated evolution time $t = \pi \lfloor (x + \ell_{\mathrm{eff}})/(\sqrt{2}\pi) \rfloor = \Theta(m^4)$ first, each input and output wire is truncated to a finite path of length $L_{\mathrm{wire}} > \max(x, 2t)$ (polynomial in $m$), with the coordinate-$0$ vertex $v_{\mathrm{out}}(s)$ adjacent to the final widget (Section VII, Eq. (40)) designated as the output vertex for $s$. Hence $\Gamma_C$ has $2^n \mathrm{poly}(m)$ vertices, exponentially many in $n$, but vertices have names of $\mathrm{poly}(n, m)$ bits and the neighbours of any vertex are computable from $C$ in classical time $\mathrm{poly}(n, m)$.

(b) *Dynamics and bounded-error simulation.* Start from the single vertex at distance $x$ from the first widget on the input wire of $s = 0^n$, evolve under $e^{-iAt}$ for the adjacency matrix $A$ of $\Gamma_C$ for the designated time $t = \pi \lfloor (x + \ell_{\mathrm{eff}})/(\sqrt{2}\pi) \rfloor$, and measure in the vertex basis. By the paper's scattering, momentum-filter, bound-state and finite-wire truncation analysis (Sections IV–VII, Eq. (40)), the amplitude vector $a = (a_s)_{s \in \{0,1\}^n}$ at the designated output vertices $\{v_{\mathrm{out}}(s) : s \in \{0,1\}^n\}$ satisfies $\|a\|_2^2 = \Omega(1/m^4)$, and when the outcome is $v_{\mathrm{out}}(s)$ the simulator outputs $s$ (restarting otherwise). Conditioned on landing in $\{v_{\mathrm{out}}(s)\}$, the induced distribution on $s$ approximates $s \mapsto |\langle s | U | 0^n \rangle|^2$ closely enough (by choosing the constant in $x = \Theta(m^4)$ sufficiently large) to simulate the bounded-error decision output of $C$ with bounded error, in expected walk evolution time $\mathrm{poly}(m)$ and expected total classical and quantum processing time $\mathrm{poly}(n, m)$ (including reading out the $n$-bit string $s$). (For $m = 0$, $U = I$ and outputting $0^n$ deterministically requires no walk.)

Hence continuous-time quantum walks on bounded-degree graphs given by such succinct descriptions are universal for quantum computation. No explicit graph of size polynomial in $n$ is claimed.

## Expansion

On an infinite path, the adjacency operator has momentum eigenstates of energy $2\cos k$; attaching a finite graph to several semi-infinite paths gives incoming scattering states whose transmission and reflection coefficients form a unitary S-matrix depending on $k$. Childs designs widgets with perfect transmission at momentum $k = -\pi/4$ whose transmission coefficients implement CNOT, the phase gate and the basis change on the wires representing the basis states; since there is no reflection at that momentum, coefficients of concatenated widgets multiply, so a sequence of widgets implements the circuit. Momentum-filter widgets suppress all momenta except those near $-\pi/4$ and $-3\pi/4$, and a momentum-separation widget, whose effective length differs at these two momenta, isolates the $-\pi/4$ component in time, so the walk can start at a single vertex rather than a prepared wave packet; stationary-phase estimates control the propagation of the surviving wave packet, the contribution of bound states is argued negligible by starting at distance $\Theta(m^4)$, and truncating the wires at length about twice the evolution time has negligible effect.

Key unstated prerequisites needed before this node is ready for formalization:

- Scattering theory for continuous-time walks on infinite paths with finite attached graphs, and unitarity of the momentum-dependent S-matrix.
- Stationary-phase bounds for wave-packet propagation, momentum filtering, and the treatment of bound states and wire truncation over polynomial times.
- Density of the subgroup generated by the gate set, and composition of approximate gate implementations.
- Succinct graph descriptions and polynomial-time neighbour computation.

## Depends on

- [Exact universality of CNOT and single-qubit gates](../../../quantum-foundations/exact-universality-of-cnot-and-single-qubit-gates.md)

## Proof depends on

- [Exact universality of CNOT and single-qubit gates](../../../quantum-foundations/exact-universality-of-cnot-and-single-qubit-gates.md)
- [Dense inverse-closed gate sets and epsilon-nets in SU(d)](../../solovay-kitaev-gate-compilation/dense-gate-sets-and-epsilon-nets.md)

## Sources

- A. M. Childs, “Universal Computation by Quantum Walk”, *Physical Review Letters* 102(18) (2009), 180501, [doi:10.1103/physrevlett.102.180501](https://doi.org/10.1103/physrevlett.102.180501) (Section II for scattering on graphs, Section III for the gate widgets and the exponential-but-succinct graph, Section IV for momentum filtering, Section VI for bound states, Section VII for the start vertex, evolution time and output rule).
