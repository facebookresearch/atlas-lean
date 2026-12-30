# Halting signals in the first column

Given a deterministic machine with a left-end marker, starting on the marker with blank input, one can compute finite tile data $T,H,V,I,J,F$ with these properties:

- Exactly one quadrant tiling satisfies the two adjacency relations and the bottom-row restrictions, without imposing the target.
- It hits the first-column target if and only if the machine halts.
- If it hits the target, it is eventually periodic in both directions with both periods equal to one.

The input table is finite and lists all transitions at nonhalting states. A step either writes or moves. At the marker it moves right. Halting at time zero is allowed.

## Depends on

- [Quadrant tilings with a first-column target](quadrant-tilings-with-a-first-column-target.md)
- [Turing machines with a left-end marker and their computation from the empty tape](../../interval-temporal-logics/turing-machines-with-a-left-end-marker.md)

## Proof depends on

None.

## Sources

Derived here from the transition rules. The extra signal records arrival at the left boundary, not recurrence of a machine state.
