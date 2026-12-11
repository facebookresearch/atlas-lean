# The machine argument for piecewise affine mortality

The machine problem in Kari's construction asks whether a given deterministic Turing machine has *some* configuration from which it never halts. Its tape is infinite in both directions and may contain infinitely many nonblank symbols. The two halves of the tape are represented by two real coordinates, with the state included in the encoding. Each machine transition is simulated by a rational affine branch on a unit square.

## Depends on

- [Immortal points of rational piecewise affine maps](immortal-points-of-rational-piecewise-affine-maps.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Separate Hooper's undecidability result for arbitrary machine configurations from Kari's effective encoding of the transition rules. Track the time indices in the affine problem: Kari's formulation below uses nonnegative iterates, whereas Aubrun and Kari use integer iterates.

## Sources

- Jarkko Kari, [“On the Undecidability of the Tiling Problem”](https://doi.org/10.1007/978-3-540-77566-9_7), SOFSEM 2008, LNCS 4910, §2, pp. 75–76 (machine configurations, the two-coordinate simulation and the forward-time mortality problem; cites P. K. Hooper's [machine immortality theorem](https://doi.org/10.2307/2269811)).
- Nathalie Aubrun and Jarkko Kari, [“Tiling problems on Baumslag-Solitar groups”](https://doi.org/10.4204/EPTCS.128.12), MCU 2013, EPTCS 128, §4, pp. 44–45 (integer-time formulation and attribution of its machine argument).
