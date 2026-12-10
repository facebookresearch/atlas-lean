# Cross Triple Weight

The weight of the bits `b`, `y`, `z` of the base, left and right samples at thresholds `a`,
 `q`, `r` in the cross coupling: `bitWeight a b * bitWeight q y * bitWeight r z` in mode `before`
 (three independent labels), `overlapWeight a q b y * bitWeight r z` in mode `flip` (base and left
 share a label) and `tripleOverlapWeight a q r b y z` in mode `after` (one shared label).
