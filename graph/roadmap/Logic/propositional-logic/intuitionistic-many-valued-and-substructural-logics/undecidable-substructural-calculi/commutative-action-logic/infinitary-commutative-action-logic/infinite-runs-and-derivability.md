# Infinite runs and derivability in CommACTω

A deterministic 3-counter machine runs forever on an input exactly when the sequent of the machine on that input is derivable in $\mathbf{CommACT}_\omega$.

**Theorem (Kuznetsov).** Let $\mathcal{M}$ be a [deterministic 3-counter machine](../deterministic-three-counter-machines.md) and $x \in \mathbb{N}$. Then $\mathcal{M}$ runs forever on $x$ if and only if [the sequent of $\mathcal{M}$ on input $x$](../sequent-of-a-counter-machine.md),

$$
E^*, q_S, \mathsf{a}^x \vdash D,
$$

is derivable in [$\mathbf{CommACT}_\omega$](../infinitary-commutative-action-logic-calculus.md).

## Depends on

- [Deterministic 3-counter machines](../deterministic-three-counter-machines.md)
- [The sequent of a 3-counter machine on an input](../sequent-of-a-counter-machine.md)
- [The infinitary calculus CommACTω](../infinitary-commutative-action-logic-calculus.md)

## Proof depends on

- [Runs of k steps and derivability in CommACTω](k-step-runs-and-derivability.md)

## Remarks

The source's claims beyond the statement above. Theorem 6 (p. 11) concludes that $\mathbf{CommACT}_\omega$ is $\Pi^0_1$-hard. Its proof from Lemma 1 obtains $E^*, q_S, \mathsf{a}^x \vdash D$ from the sequents $E^n, q_S, \mathsf{a}^x \vdash D$, $n \geq 0$, by ${*}L$, while cut with $E^n \vdash E^*$ gives each of these sequents back from it; so $(*)$ is derivable exactly when $\mathcal{M}$ can make any finite number of steps from $\langle q_S, x, 0, 0 \rangle$, which for a deterministic machine means that it runs forever (p. 11).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 3.3, Theorem 6 and its proof, p. 11.
