# Multiplicative subexponential logic with two linear subexponentials is undecidable

Fix the [three-label signature](msel-three-label-signature.md) $\Xi$ with incomparable linear labels $a,b$ below the sole unbounded label $\infty$.

**Theorem (Chaudhuri, Corollary 12).** Derivability in classical propositional multiplicative subexponential logic $\mathrm{MSEL}_\Xi$ is undecidable. There is no algorithm that, on every input consisting of a nonempty finite multiset $\Gamma$ of [multiplicative subexponential formulas](sel-formulas.md) over $\Xi$, decides whether $\vdash_{\Xi}\Gamma$ has a [one-sided derivation](sel-sequent-calculus.md).

## Depends on

- [The three-label signature for the Minsky machine encoding](msel-three-label-signature.md)
- [Formulas of propositional subexponential logic and its multiplicative fragment](sel-formulas.md)
- [One-sided sequent calculus for SEL and MSEL](sel-sequent-calculus.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of halting for the two-register machines encoded in MSEL](msel-two-register-halting.md)
- [From a halting trace to an MSEL derivation](msel-halting-implies-derivability.md)
- [From an MSEL derivation to a halting trace](msel-derivability-implies-halting.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. In the [encoding](msel-machine-encoding.md), the instruction formulas can be reused, but the register formulas are linear resources. A zero test on one register uses promotion at the other register's label, without an additive connective (§3, pp. 4–5; §5, p. 7). The reverse direction uses [soundness and completeness of focusing](sel-focusing.md) to recover a halting trace from a proof (§4, Theorems 10–11).

Chaudhuri contrasts this result with decidability for purely multiplicative linear logic and undecidability with both exponentials and additives (§1, p. 1). The paper leaves the [decision problem for multiplicative-exponential linear logic](../../../proof-theory/cut-elimination-for-classical-linear-logic/decidability-of-multiplicative-exponential-linear-logic.md) open (§5, p. 7).

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §1, p. 1; §2, Figure 1 and Theorem 4, pp. 2–3; §3, Definitions 5–8 and Theorem 9, pp. 4–5; §4, Theorems 10–11 and Corollary 12 with its proof, pp. 6–7; §5, p. 7.
