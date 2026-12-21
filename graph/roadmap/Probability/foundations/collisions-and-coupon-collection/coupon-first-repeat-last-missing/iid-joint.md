# Transport to an independent uniform stream

Let $\mu$ be a measure under which
$X_0,\ldots,X_{t-1}$ are independent, a.e.-measurable and uniform on $n$ labels; by
`iIndepFun.isProbabilityMeasure`, $\mu$ is then a probability measure. The probability that the
first $k$ draws (all $t$ draws if $k\ge t$) are pairwise distinct and exactly $m$ labels are
missing is `joint n k t m`.

## Sources

- `BallsIntoBins.map_eq_uniformOn` for independent uniform placements.
