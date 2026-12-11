# Finite tile rules for the two blank-input simulations

Two planar presentations in Gayral and Sablik simulate a given Turing machine $M$ on the empty input. Their Robinson layer uses matching dotted and dashed lines to align neighboring macro-tiles. The macro-tiles carry larger and larger space-time diagrams on red squares. Patches of a diagram communicate across the intervening smaller squares; the simulation at scale $n$ fits into a macro-tile of order $2n+1$.

For $P_1(M)$, bumpy corners start black. A computation that halts may switch from the red–black regime to a blue–green square; above such a switch the computation stops. For $S_1(M)$, red–black and blue–green travel on parallel channels. The second channel is initially free, but halting forces the border of the red square to be blue. Simulations at larger scales are still allowed.

The construction task is to specify the common alignment tiles, machine transition tiles and the two different boundary rules as effective finite forbidden-pattern tables. The squares simulate a machine with a semi-infinite tape; halting does not prohibit the tiling.

## Depends on

- [Subshifts of finite type](../../wang-tiles/aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [The red–black Robinson tile set](red-black-robinson-tiles.md)
- [The halting set](../../../degrees-and-hierarchies/turing-reducibility/halting-set.md)

## Proof depends on

None.

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, §§5.1.1 and 5.2, Figures 5–6.
