# Cg Cut

The Chvátal–Gomory cut in direction `a`, with the support supremum rounded down.
Intersecting with `K` also makes the cut of an empty relaxation empty. This is the
applied cut for bounded-above directional support; on unbounded support the formula
uses Lean's default `sSup` value rather than a valid cut.
