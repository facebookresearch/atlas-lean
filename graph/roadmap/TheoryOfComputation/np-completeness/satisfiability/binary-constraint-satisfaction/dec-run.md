# One decrement

From `dec₁ e` with $J$ holding the binary encoding of $n + 1$ (least
significant bit on top) and $D$ empty, the machine reaches `skRd e` within
$2|\mathrm{enc}(n + 1)| + 3$ steps, with $J$ holding the encoding of $n$, $D$ empty, and every
other stack kept.
