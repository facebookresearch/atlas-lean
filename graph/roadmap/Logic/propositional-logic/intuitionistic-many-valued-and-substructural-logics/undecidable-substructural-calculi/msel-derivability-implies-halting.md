# From an MSEL derivation to a halting trace

For the [encoding](msel-machine-encoding.md) over the [three-label signature](msel-three-label-signature.md) $\Xi$, Chaudhuri states the following in Theorem 11. Let $\Pi$ encode the transitions of a [two-register machine](msel-two-register-machines.md) and $E(c_0)$ its initial configuration $c_0$. If

$$
\vdash_{\Xi} {?}^{\infty}\Pi,E(c_0)
$$

is [derivable in $\mathrm{MSEL}_\Xi$](sel-sequent-calculus.md), then the machine halts from $c_0$.

## Depends on

- [Two-register machines with a labelled halt transition](msel-two-register-machines.md)
- [The three-label signature for the Minsky machine encoding](msel-three-label-signature.md)
- [One-sided sequent calculus for SEL and MSEL](sel-sequent-calculus.md)
- [MSEL sequent encoding a two-register machine and an initial configuration](msel-machine-encoding.md)

## Proof depends on

- [Soundness and completeness of focusing for SEL](sel-focusing.md)

## Expansion

The proof on pp. 6–7 uses Theorem 10 to obtain a [focused proof](sel-focused-calculus.md). At the encoded configuration the proof rules out selecting a register formula by $\mathrm{ldecide}$ and examines the instruction selected by $\mathrm{udecide}$. For example, focusing on $q\otimes {!}^b\neg r$ yields the zero test on $a$ followed by the trace from the successor configuration. Selecting $q\otimes\neg h$ gives the one-instruction trace $\mathrm{halt}$.

A breakdown needs to match these choices to enabled transitions at the current register values. Definition 3 requires each transition to fit a scheme in (1); Definition 7 records states and instruction labels in $\Pi$, not the particular register values. The interpretation of a machine's finite diagram as transitions for all valuations satisfying an instruction's guard needs to be made explicit.

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §2.2, Definition 3 and (1), p. 3; §3, Definitions 6–8, p. 4; §4, Theorems 10–11 and proof of Theorem 11, pp. 6–7.
