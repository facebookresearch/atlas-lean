# Weakly-strongly universal generalized register machine with two working registers

Appending an $8$-instruction base-$7$ decoding phase into a third increment-only output register to the $112$-instruction two-register reduction of Korec's $U_{22}$ yields a deterministic weakly-strongly universal generalized register machine with $2$ decrementable working registers and $1$ increment-only output register using $120$ generalized $\mathrm{SUB}$-instructions without cleaning, or $121$ with both working registers empty at halting, under a joint single-register input encoding in register $1$ and unencoded output in register $3$.

**Theorem (Alhazov–Freund).** There exists a deterministic generalized register machine with $3$ registers, consisting of $2$ decrementable working registers (registers $1$ and $2$) and $1$ increment-only output register (register $3$), start label $q_1$, and:

1. $120$ generalized $\mathrm{SUB}$-instructions (plus halt label $h_8 : \mathrm{HALT}$) when register $2$ halts at $0$ while residual contents may remain in register $1$;
2. $121$ generalized $\mathrm{SUB}$-instructions (plus halt label $h_9 : \mathrm{HALT}$) when both working registers $1$ and $2$ halt at $0$,

which is weakly-strongly universal under the following joint-input, third-register-output I/O convention (distinct from the separate-input, first-register-output $\Phi_M^2$ convention of Section 2.2):

- *Initial configuration:* At start label $q_1$ (allocated to register $1$), register $1$ holds the single joint prime-exponent input code $11^{g(x)} \cdot 13^{y}$ (encoding the program code $g(x)$ in $R_1$ and unencoded input $y$ in $R_2$ of Korec's $8$-register strongly universal machine $U_{22}$, with all other simulated registers zero, under primes $R_5 \mapsto 2$, $R_6 \mapsto 3$, $R_4 \mapsto 5$, $R_0 \mapsto 7$, $R_1 \mapsto 11$, $R_2 \mapsto 13$, $R_7 \mapsto 17$, $R_3 \mapsto 19$), while registers $2$ and $3$ hold $0$.
- *Halting and output:* Upon reaching $h_8 : \mathrm{HALT}$ ($120$-instruction variant) or $h_9 : \mathrm{HALT}$ ($121$-instruction variant), the unencoded output $\varphi_x(y)$ stands in register $3$ (and computation diverges if $\varphi_x(y)$ is undefined).

Specifically, starting from the $112$-instruction generalized $2$-register reduction of $U_{22}$ (which reaches label $q_h$ with $R_1 = 0$, $R_3 = 0$, and $R_2$ holding the prime-exponent encoding in which the exponent of $7$ is the final value of $R_0$ in $U_{22}$), replacing $q_h : \mathrm{HALT}$ by an $8$-instruction decoding phase performing repeated division of register $2$ by $7$ with one increment of register $3$ per cycle, iterated until a nonzero remainder occurs, yields the $120$-instruction machine with halt label $h_8 : \mathrm{HALT}$, and adding the clearing instruction $h_8 : (\mathrm{SUB}(1), h_8, h_9)$ with halt label $h_9 : \mathrm{HALT}$ yields the $121$-instruction machine with empty working registers.

## Remarks

The source's claims beyond the statement above. The rule list printed on p. 238 of Alhazov and Freund (2015, Section 3.2) places $\mathrm{ADD}(3)$ in $h_6$.

## Depends on

- [Weak, weak-strong, and generalized universal register machines](generalized-register-machines-and-weak-strong-universality.md)
- [Korec's small universal register machines U_22 and U_20](korec-small-universal-register-machines.md)

## Proof depends on

- [Korec's small universal register machines U_22 and U_20](korec-small-universal-register-machines.md)
- [Minsky's prime-exponent simulation of k-counter machines by two-counter machines](../tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)

## Sources

- A. Alhazov and R. Freund, "Variants of Small Universal P Systems with Catalysts", *Fundamenta Informaticae* 138(1–2):227–250, 2015, [doi:10.3233/FI-2015-1209](https://doi.org/10.3233/FI-2015-1209); read in the institutional repository copy ([PDF](https://ibn.idsi.md/sites/default/files/imag_file/alhazov2015.pdf)): Section 2.2 (p. 231, Definition 2.3) and Section 3.2 (pp. 236–238, $112$-instruction $U_{22}$ reduction and $120$/$121$-instruction decoding extensions).
