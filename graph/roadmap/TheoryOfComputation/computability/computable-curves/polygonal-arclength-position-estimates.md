# Recovering arclength positions from polygonal paths

This node covers the approximation estimates in the proof of Theorem 5.1. The input curve is simple and rectifiable and has a computable parametrization. The proof uses an oracle for the intrinsic length of its image, not for the distance traveled by the given parametrization.

## Expansion

Separate the choice of a polygonal path from the estimates that locate points along it. In the proof, the path is a longest path in a minimum spanning tree of the samples. The calculation of the shortest distance between the path’s endpoints inside a polygonal neighborhood is one of the computational steps to separate: the proof tests that distance as well as the length of the path itself. With the orientation fixed by approximate endpoint locations, the proof estimates first the two endpoints and then the error at an interior constant-speed parameter value.

## Depends on

- [Computable parametrizations in the bit model](bit-computable-parametrizations.md)
- [Intrinsic length of a simple curve](intrinsic-length-of-a-simple-curve.md)

## Proof depends on

- [Cautious polygonal approximation of a computable curve](cautious-polygonal-approximator.md)
- [Length estimates for cautious polygonal approximations](polygonal-length-estimates.md)
- [The intrinsic length of a computably parametrized simple rectifiable curve is lower semicomputable](lower-semicomputability-of-intrinsic-length.md)

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [proof of Theorem 5.1](https://arxiv.org/abs/0802.4312v2).
