# Watrous: unbounded-error quantum space equals probabilistic space

Watrous proved that unbounded-error quantum Turing machines using space $s$ recognize exactly the same languages as unbounded-error probabilistic machines using space $O(s)$, for every space bound $s$ at least logarithmic, so bounded-error quantum space $s$ lies in deterministic space $O(s^2)$.

**Theorem (Watrous, 1999).** For every space-constructible function $s(n) \ge \log n$, the class of languages recognized with unbounded error by quantum Turing machines with algebraic transition amplitudes running in space $O(s)$ equals the class $\mathrm{PrSPACE}(s)$ of languages recognized with unbounded error by probabilistic Turing machines running in space $O(s)$. Consequently, languages recognized with bounded error by such quantum machines in space $O(s)$ belong to $\mathrm{DSPACE}(s^2)$.

## Expansion

Simulating probabilistic space by quantum space uses reversible simulation of the probabilistic machine with its random bits replaced by Hadamard gates. Conversely, the acceptance probability of a space-$s$ quantum machine is expressed through the entries of powers of an exponential-size matrix with algebraic entries, which reduces to comparing $\mathrm{GapL}$-type functions on configurations; such comparisons are performed by unbounded-error probabilistic machines in space $O(s)$. The $\mathrm{DSPACE}(s^2)$ bound follows from $\mathrm{PrSPACE}(s) \subseteq \mathrm{DSPACE}(s^2)$ (Borodin, Jung).

Key unstated prerequisites needed before this node is ready for formalization:

- Space-bounded quantum Turing machines with algebraic amplitudes and their configuration matrices.
- Unbounded-error probabilistic space, $\mathrm{GapL}$ and the inclusion $\mathrm{PrSPACE}(s) \subseteq \mathrm{DSPACE}(s^2)$.
- Reversible simulation of space-bounded probabilistic computation.

## Depends on

- [BQP is contained in PSPACE](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pspace.md)

## Proof depends on

- [BQP is contained in PSPACE](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pspace.md)

## Sources

- J. Watrous, “Space-Bounded Quantum Complexity”, *Journal of Computer and System Sciences* 59(2) (1999), 281–326, [doi:10.1006/jcss.1999.1655](https://doi.org/10.1006/jcss.1999.1655) (main theorems, stated in Section 1).
