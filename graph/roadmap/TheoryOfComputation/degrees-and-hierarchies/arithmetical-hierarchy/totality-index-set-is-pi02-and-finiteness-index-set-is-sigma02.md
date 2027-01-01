# TOT is Π⁰₂ and FIN is Σ⁰₂

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages, and write $W_e=\mathrm{dom}(\varphi_e)$.

**Theorem.** The [totality index set](../../computability/undecidable-properties-of-programs/totality-problem-for-programs/total-code.md) $\mathrm{TOT} = \{e : W_e = \mathbb N\}$ is in [$\Pi^0_2$](is-pi.md), and the [finiteness index set](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md) $\mathrm{FIN} = \{e : W_e \text{ is finite}\}$ is in [$\Sigma^0_2$](is-sigma.md). Writing $W_{e,s}$ for the elements enumerated into $W_e$ within $s$ steps,

$$
e \in \mathrm{TOT} \iff \forall x\, \exists s\ x \in W_{e,s}, \qquad e \in \mathrm{FIN} \iff \exists x\, \forall y\, \forall s\ (y \in W_{e,s} \to y < x).
$$

## Depends on

- [The arithmetical class $\Pi_n$](is-pi.md)
- [The arithmetical class $\Sigma_n$](is-sigma.md)
- [Total codes](../../computability/undecidable-properties-of-programs/totality-problem-for-programs/total-code.md)
- [Codes with finite domain](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md)

## Proof depends on

- [Σ₁ is the class of recursively enumerable predicates](sigma-one-eq-re.md)
- [The hierarchy is closed under computable precomposition](comp-closure.md)
- [Computable predicates are closed under precomposition with pairing](computable-pred-comp-prod.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40 ("EMP, TOT, FIN, and REC"), the first part of the proof of Proposition 40.2.
