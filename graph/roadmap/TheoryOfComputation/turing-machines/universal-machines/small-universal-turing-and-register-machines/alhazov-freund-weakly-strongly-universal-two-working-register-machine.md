# Weakly-strongly universal generalized register machine with two working registers

Appending an $8$-instruction base-$7$ decoding loop into a third increment-only output register to the $112$-instruction two-register reduction of Korec's $U_{22}$ yields a deterministic weakly-strongly universal generalized register machine with $2$ decrementable working registers and $1$ increment-only output register using $120$ generalized $\mathrm{SUB}$-instructions without cleaning, or $121$ with both working registers empty at halting.

**Theorem (Alhazov–Freund).** There exists a deterministic weakly-strongly universal generalized register machine with $3$ registers, of which only $2$ are decrementable working registers (registers $1$ and $2$) and the third (register $3$) is an increment-only output register receiving the unencoded output, having:

1. $120$ generalized $\mathrm{SUB}$-instructions (plus $\mathrm{HALT}$) when register $2$ halts empty while residual contents may remain in register $1$;
2. $121$ generalized $\mathrm{SUB}$-instructions (plus $\mathrm{HALT}$) when both working registers $1$ and $2$ halt empty.

Specifically, starting from the $112$-instruction generalized $2$-register reduction of Korec's strongly universal $U_{22}$ (which encodes register $R_0$ of $U_{22}$ as the exponent of prime $7$ in register $2$ upon reaching $q_h$), replacing $q_h : \mathrm{HALT}$ by an $8$-instruction decoding phase that repeatedly divides register $2$ by $7$ into register $1$ (six sequential decrement steps checking divisibility by $7$ and halting at $h_8$ upon a nonzero remainder, plus a recopying loop from register $1$ back to register $2$) while incrementing register $3$ once per completed division cycle gives the $120$-instruction machine, and adding the clearing instruction $h_8 : (\mathrm{SUB}(1), h_8, h_9)$ with halt label $h_9$ gives the $121$-instruction machine with empty working registers.

## Depends on

- [Weak, weak-strong, and generalized universal register machines](generalized-register-machines-and-weak-strong-universality.md)
- [Korec's small universal register machines U_22 and U_20](korec-small-universal-register-machines.md)

## Proof depends on

- [Korec's small universal register machines U_22 and U_20](korec-small-universal-register-machines.md)
- [Minsky's prime-exponent simulation of k-counter machines by two-counter machines](../tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)

## Sources

- A. Alhazov and R. Freund, "Variants of Small Universal P Systems with Catalysts", *Fundamenta Informaticae* 138(1–2):227–250, 2015, [doi:10.3233/FI-2015-1209](https://doi.org/10.3233/FI-2015-1209); read in the institutional repository copy ([PDF](https://ibn.idsi.md/sites/default/files/imag_file/alhazov2015.pdf)): Section 2.2 (p. 231, Definition 2.3) and Section 3.2 (pp. 237–238, $112$-instruction $U_{22}$ reduction and $120$/$121$-instruction decoding extensions).
