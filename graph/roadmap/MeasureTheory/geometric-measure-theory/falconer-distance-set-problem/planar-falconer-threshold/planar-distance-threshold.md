# Planar distance threshold

The planar distance threshold is the infimum, taken in
$[0, \infty]$, of the admissible planar thresholds, that is, of all $s \in [0, 2]$ such that
every compact subset $E$ of the Euclidean plane $\mathbb{R}^2$ with Hausdorff dimension greater
than $s$ has a distance set of positive Lebesgue measure.

## Sources

- optimization catalogue C34a. The finite ENNReal representation retains the source's order and measure; finiteness is proved below (`planarDistanceThreshold_ne_top`), from which the real roundtrip follows by `ENNReal.ofReal_toReal`.
