# Runs of k steps and derivability in CommACTω

A deterministic 3-counter machine can perform $k$ steps from a configuration exactly when the sequent with $k$ copies of its instruction formula and that configuration is derivable in $\mathbf{CommACT}_\omega$.

Let $\mathcal{M}$ be a [deterministic 3-counter machine](../deterministic-three-counter-machines.md), with the formulas $E$ and $D$ of [the sequent of a 3-counter machine on an input](../sequent-of-a-counter-machine.md).

**Lemma (Kuznetsov).** For every $k \in \mathbb{N}$ and every configuration $\langle p, a, b, c \rangle$ of $\mathcal{M}$, the machine $\mathcal{M}$ can perform $k$ steps starting from $\langle p, a, b, c \rangle$ if and only if the sequent

$$
E^k, p, \mathsf{a}^a, \mathsf{b}^b, \mathsf{c}^c \vdash D
$$

is derivable in [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md).

## Depends on

- [Deterministic 3-counter machines](../deterministic-three-counter-machines.md)
- [The sequent of a 3-counter machine on an input](../sequent-of-a-counter-machine.md)
- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)

## Proof depends on

- [Cut elimination for CommACTω](cut-elimination.md)

## Remarks

The source's statement reads "Minsky machine $\mathcal{M}$ can perform $k$ steps of execution starting from configuration $\langle p, a,b,c \rangle$ if and only if the sequent $E^k, p, \mathsf{a}^a, \mathsf{b}^b, \mathsf{c}^c \vdash D$." (Lemma 1, p. 11), without a predicate; its proof derives the sequent in $\mathbf{CommACT}_\omega$ for the "only if" part and analyzes "the cut-free derivation of $E^k, p, \mathsf{a}^a, \mathsf{b}^b, \mathsf{c}^c \vdash D$" for the "if" part (pp. 11–16), and the page reads the statement with "is derivable in $\mathbf{CommACT}_\omega$".

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 3.3, Lemma 1 and its proof, pp. 11–16.
