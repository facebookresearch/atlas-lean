# Paired Aligned Margin Schedule

An interleaved schedule of horizontal and vertical margins, both tending to infinity, such that
for the primal and the dual band family `vertical n` is at least the margin that the left/right
bands at horizontal margin `horizontal n` need to fit between the bottom and top bases
(`fullVerticalRequirement`, which adds differences of base coordinates to the band radii), and
`horizontal (n + 1)` is at least the margin that the bottom/top bands at `vertical n` need to fit
between the left and right bases (`fullHorizontalRequirement`), together with external requirements
`verticalRequirement`, `horizontalRequirement`.
