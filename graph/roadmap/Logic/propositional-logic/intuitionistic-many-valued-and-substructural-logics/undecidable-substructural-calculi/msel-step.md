# The MSEL rule for a single machine transition

Suppose $c\xrightarrow{i} d$ is a transition of a [two-register machine](msel-two-register-machines.md) with instruction label $i$. Write $\Pi$ for the machine's instruction context and $E$ for the [configuration encoding](msel-machine-encoding.md) over the [three-label signature](msel-three-label-signature.md) $\Xi$. The following rule is derivable in the [one-sided calculus](sel-sequent-calculus.md) for $\mathrm{MSEL}_\Xi$:

$$
\frac{\vdash_{\Xi} {?}^{\infty}\Pi,E(d)}{\vdash_{\Xi} {?}^{\infty}\Pi,E(c)}.
$$

## Depends on

- [Two-register machines with a labelled halt transition](msel-two-register-machines.md)
- [The three-label signature for the Minsky machine encoding](msel-three-label-signature.md)
- [One-sided sequent calculus for SEL and MSEL](sel-sequent-calculus.md)
- [MSEL sequent encoding a two-register machine and an initial configuration](msel-machine-encoding.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For the zero test on $a$, promotion at $b$ permits the labels $b$ and $\infty$ but not $a$ (p. 4). In the $\mathrm{halt}$ case the proof switches to the auxiliary atom $h$, consumes the register formulas and finishes using $h\otimes {!}^{\infty}1$ (p. 5).

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §3, Definitions 5–8 and the rule displayed at the start of the proof of Theorem 9, p. 4, with its derivations on pp. 4–5.
