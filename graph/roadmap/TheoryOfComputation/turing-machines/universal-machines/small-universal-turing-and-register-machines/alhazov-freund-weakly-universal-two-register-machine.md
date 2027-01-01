# Weakly universal generalized two-register machine with 92 instructions

Applying an optimized prime-exponent two-register reduction with alternating register allocations and embedded zero-test increments to Korec's $7$-register machine $U_{20}$ yields a deterministic weakly universal generalized $2$-register machine with $92$ generalized $\mathrm{SUB}$-instructions (plus $\mathrm{HALT}$), operating under a joint single-register input encoding in register $1$ and producing its encoded output in register $2$.

**Theorem (Alhazov–Freund).** There exists a deterministic generalized register machine $M$ with $2$ registers (registers $1$ and $2$), start label $q_1$, halt label $q_h$, and $92$ generalized $\mathrm{SUB}$-instructions (plus $q_h : \mathrm{HALT}$) that is weakly universal under the following joint-input, second-register-output I/O convention (distinct from the separate-input, first-register-output $\Phi_M^2$ convention of Section 2.2):

- *Initial configuration:* At start label $q_1$ (allocated to register $1$), register $1$ holds the single joint prime-exponent input code $11^{g(x)} \cdot 13^{h(y)}$ (encoding the program code $g(x)$ in $R_1$ and input code $h(y)$ in $R_2$ of Korec's $7$-register machine $U_{20}$, with all other simulated registers zero), and register $2$ holds $0$.
- *Halting and output:* Computation halts upon reaching $q_h : \mathrm{HALT}$ (allocated to register $2$), at which point register $1$ holds $0$ and register $2$ holds a prime-exponent encoded output $R_2^{\mathrm{final}}$ (whose exponent of $7$ equals the final value of $R_0$ in $U_{20}$) such that a fixed computable decoding function $f$ satisfies $\varphi_x(y) = f(R_2^{\mathrm{final}})$ (Kleene equality) for all $x, y \in \mathbb{N}$.

Specifically, encoding the $7$ active registers $R_5, R_6, R_4, R_0, R_1, R_2, R_7$ of Korec's weakly universal machine $U_{20}$ as exponents of the first seven primes $2, 3, 5, 7, 11, 13, 17$ respectively, partitioning the non-embedded states of $U_{20}$ between the two working registers (register $1$: $q_1, q_6, q_9, q_{12}, q_{33}, q_{18}, q_{22}, q_{23}, q_{27}$; register $2$: $q_3, q_4, q_7, q_{10}, q_{13}, q_{14}, q_{16}, q_{20}, q_{32}, q_h$) so that recopying is skipped for every transition except $q_{13} \to q_1$ and $q_{16} \to q_{23}$, and embedding the consecutive increments $q_{30}, q_{31}$ into the preceding zero-test of $q_{20}$, produces the $92$ generalized $\mathrm{SUB}$-instructions.

## Remarks

The source's claims beyond the statement above. Applying the analogous prime-exponent reduction with primes $2, 3, 5, 7, 11, 13, 17, 19$ (assigning $19$ to $R_3$, keeping $q_{25}$, embedding $q_{29}$ into the zero-test of $q_{27}$ and $q_{30}, q_{31}$ into $q_{20}$, and recopying only on $q_{13} \to q_1$ and $q_{23} \to q_{32}$) to Korec's $8$-register strongly universal machine $U_{22}$ yields a weakly universal generalized $2$-register machine with $112$ generalized $\mathrm{SUB}$-instructions under the same joint-input, register-$2$-output convention (with initial register $1$ equal to $11^{g(x)} \cdot 13^y$, register $2$ equal to $0$, and halting at $q_h$ with $R_1 = 0$ and the encoded output in register $2$; Alhazov and Freund 2015, Section 3.2, pp. 237–238). Alhazov and Freund also argue from two vertex-disjoint undirected cycles in each state graph that at least two recopyings are necessary, and report computer confirmation that the optimal allocation of registers to states is unique up to swapping the two registers (pp. 237–238).

## Depends on

- [Weak, weak-strong, and generalized universal register machines](generalized-register-machines-and-weak-strong-universality.md)
- [Korec's small universal register machines U_22 and U_20](korec-small-universal-register-machines.md)

## Proof depends on

- [Korec's small universal register machines U_22 and U_20](korec-small-universal-register-machines.md)
- [Minsky's prime-exponent simulation of k-counter machines by two-counter machines](../tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)

## Sources

- A. Alhazov and R. Freund, "Variants of Small Universal P Systems with Catalysts", *Fundamenta Informaticae* 138(1–2):227–250, 2015, [doi:10.3233/FI-2015-1209](https://doi.org/10.3233/FI-2015-1209); read in the institutional repository copy ([PDF](https://ibn.idsi.md/sites/default/files/imag_file/alhazov2015.pdf)): Section 3.1 (pp. 235–236, Figure 1 and generalized forms of $U_{22}$ and $U_{20}$) and Section 3.2 (pp. 236–239, $112$-instruction reduction from $U_{22}$ and $92$-instruction reduction from $U_{20}$).
