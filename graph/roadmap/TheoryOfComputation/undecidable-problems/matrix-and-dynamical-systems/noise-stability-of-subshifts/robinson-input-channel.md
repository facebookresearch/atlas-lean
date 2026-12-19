# The Toeplitz input channel in the totality construction

For a Turing machine $M$ with finite input alphabet $\Sigma$, the planar tileset $P_2(M)$ adds an input channel to the two-channel Robinson simulation. The red scales spell either a finite word padded forever with blanks $\#$, or an infinite sequence of input letters. Between successive red scales a black channel carries one of two markers: after a letter it may choose the next symbol to be a letter or a blank, whereas after a blank only another blank is possible. Alignment channels synchronize the choices in neighboring macro-tiles of the same order.

The machine reads this input in Toeplitz order on a second, read-only tape. While decoding, the color channel stays frozen. A central marker makes the decoder idle; a blank completing a finite input starts the simulation of $M$ and permits the blue–green bit to ignite. A halt freezes it again.

The construction task is to give the finite local rules for the synchronized input tape, decoding, ignition and freezing, and to realize each padded finite input in clean tilings carrying an invariant law. The infinite-letter case has no terminating blank.

## Depends on

- [Finite tile rules for the two blank-input simulations](robinson-blank-input-simulations.md)

## Proof depends on

None.

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, §§5.3.1–5.3.2 and the input measures of Lemma 5.9.
