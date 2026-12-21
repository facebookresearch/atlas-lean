# Circular runs of 3-counter machines

A deterministic 3-counter machine runs circularly on an input when its run visits some configuration twice.

A [deterministic 3-counter machine](deterministic-three-counter-machines.md) $\mathcal{M}$ *runs circularly* on input $x \in \mathbb{N}$ when the run of $\mathcal{M}$ from its starting configuration on $x$ contains some configuration $\langle p, a, b, c \rangle$ at two different positions.

## Depends on

- [Deterministic 3-counter machines](deterministic-three-counter-machines.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. As the machine is deterministic, a run that visits a configuration twice is periodic from then on and so visits it infinitely often (Section 4.1, Definition, p. 18).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 4.1, Definition, p. 18.
