# Qubit-count and Toffoli-count upper bounds for $n$-bit Shor factoring

Compiling $n$-bit integer factoring ($2^{n-1} \le N < 2^n$) via Shor's algorithm admits explicit space–time tradeoffs: $2n + 3$ qubits with $O(n^3 \lg n)$ elementary gates (Beauregard), $2n + 2$ qubits with $O(n^3 \log n)$ Toffolis (Häner–Roetteler–Svore), and $3n + O(\lg n)$ qubits with a Toffoli count of leading term $24 n_e n^2 / \lg^2 n$ for an $n_e$-qubit exponent (Gidney–Ekerå windowed arithmetic).

Let $N = pq$ be an $n$-bit odd semiprime ($2^{n-1} \le N < 2^n$, $n \ge 4$).

**(Theorem, Beauregard 2003; Häner–Roetteler–Svore 2017; Gidney–Ekerå 2021).** The quantum part of Shor's algorithm for $N$ admits the following logical compilations:

**(1) Minimum-qubit QFT compilation (Beauregard 2003).** Using Draper's QFT modular adder with the approximate QFT (phase rotations beyond a cutoff $k_{\max} = O(\lg n)$ dropped) and the Griffiths–Niu semiclassical QFT achieves

$$
Q = 2n + 3 \text{ logical qubits}, \qquad G = O(n^3 \lg n) \text{ elementary gates in depth } O(n^3)
$$

**(2) Minimum-qubit Toffoli-only compilation (Häner–Roetteler–Svore 2017, abstract and Section 5.1).** Replacing QFT adders with in-place ripple-carry adders and dirty-ancilla carry-lookup comparators gives a purely Toffoli based modular multiplication circuit, achieving

$$
Q = 2n + 2 \text{ logical qubits}, \qquad N_{\mathrm{CCX}} = O(n^3 \log n) \text{ Toffoli gates}, \qquad D = O(n^3) \text{ depth}.
$$

**(3) Low-Toffoli windowed compilation (Gidney–Ekerå 2021, Section 2.5).** With windows of $c_e$ exponent qubits and $c_m$ factor qubits and the coset representation of modular integers, the leading term of the Toffoli count for an $n_e$-qubit exponent is $2 n_e n (2n + 2^{c_m + c_e}) / (c_m c_e)$; setting $c_e = c_m = \tfrac{1}{2}\lg n$ gives a Toffoli count with leading term $24 n_e n^2 / \lg^2 n$, using $3n + O(\lg n)$ logical qubits.

Gidney–Ekerå (2021, Table 1) give their construction's costs as $3n + 0.002 n \lg n$ abstract qubits and a Toffoli+$T/2$ count of $0.3 n^3 + 0.0005 n^3 \lg n$, with $2.7$ billion Toffoli+$T/2$ operations at $n = 2048$.

## Depends on

- [Beauregard $2n + 3$-qubit QFT modular exponentiation circuit for Shor's algorithm](beauregard-2n-plus-3-qubit-shor-modular-exponentiation.md)
- [Window sizing and $O(n^3 / \log^2 n)$ Toffoli count for windowed modular exponentiation](optimal-window-size-and-asymptotic-toffoli-count-for-windowed-shor.md)
- [Shor period finding: outcome distribution and order recovery](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-period-finding-outcome-distribution-and-order-recovery.md)
- [Shor's order-to-factor reduction](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-s-reduction-of-factoring-to-order-finding/gcd-factor-of-order.md)

## Proof depends on

- [Beauregard $2n + 3$-qubit QFT modular exponentiation circuit for Shor's algorithm](beauregard-2n-plus-3-qubit-shor-modular-exponentiation.md)
- [Window sizing and $O(n^3 / \log^2 n)$ Toffoli count for windowed modular exponentiation](optimal-window-size-and-asymptotic-toffoli-count-for-windowed-shor.md)
- [Shor success budget after approximation and repetition](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-success-budget-after-approximation-and-repetition.md)

## Sources

- S. Beauregard, *Circuit for Shor's algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185. [https://doi.org/10.26421/QIC3.2-8](https://doi.org/10.26421/QIC3.2-8)
- T. Häner, M. Roetteler and K. M. Svore, *Factoring using $2n+2$ qubits with Toffoli based modular multiplication*, Quantum Inf. Comput. 17 (2017), 673–684, abstract and Section 5.1. [https://doi.org/10.26421/QIC17.7-8-7](https://doi.org/10.26421/QIC17.7-8-7)
- C. Gidney and M. Ekerå, *How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits*, Quantum 5 (2021), 433, Sections 2–3. [https://doi.org/10.22331/q-2021-04-15-433](https://doi.org/10.22331/q-2021-04-15-433)
