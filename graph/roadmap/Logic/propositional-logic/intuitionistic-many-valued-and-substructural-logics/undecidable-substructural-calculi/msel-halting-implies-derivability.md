# From a halting trace to an MSEL derivation

For the [encoding](msel-machine-encoding.md) over the [three-label signature](msel-three-label-signature.md) $\Xi$, Chaudhuri states the following in Theorem 9. If a [two-register machine](msel-two-register-machines.md) halts from its initial configuration $c_0$, then its sequent

$$
\vdash_{\Xi} {?}^{\infty}\Pi,E(c_0)
$$

is [derivable in $\mathrm{MSEL}_\Xi$](sel-sequent-calculus.md). Here $\Pi$ encodes the transitions and $E(c_0)$ encodes the initial configuration.

## Depends on

- [Two-register machines with a labelled halt transition](msel-two-register-machines.md)
- [The three-label signature for the Minsky machine encoding](msel-three-label-signature.md)
- [One-sided sequent calculus for SEL and MSEL](sel-sequent-calculus.md)
- [MSEL sequent encoding a two-register machine and an initial configuration](msel-machine-encoding.md)

## Proof depends on

- [The MSEL rule for a single machine transition](msel-step.md)

## Expansion

The proof on pp. 4–5 works backwards along transitions. A breakdown needs to reconcile the last step with Definition 3: halting there is specified by the endpoint $(\ast,\mathbf 0)$, while the closing construction uses a transition labelled $\mathrm{halt}$. The definition does not explicitly require a trace to that endpoint to end with this label. The convention for traces starting at the endpoint also needs to be fixed.

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §2.2, Definition 3 and (1), p. 3; §3, Definitions 5–8 and Theorem 9 with its proof, pp. 4–5.
