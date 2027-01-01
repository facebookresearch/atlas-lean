# Simple closed curves on surfaces

Fix the image of a smoothly embedded circle in a closed connected oriented surface. Cutting along it exposes two boundary circles. The first article uses them to describe what survives when the original circle shrinks to a point; the others describe the circles above it in a double cover and decide whether removing one of them disconnects the cover.

- [Cutting and pinching one curve](cutting-and-pinching-one-curve.md)

## Lifting one curve to double covers

A double cover has either one circle above the curve, wrapping twice, or two circles, each wrapping once. The [character of the double cover](../../algebraic-topology/covering-spaces-and-quotient-coverings/character-of-a-double-cover.md) tells which: it says for every loop whether it exchanges the two sheets. In integral homology the class of such a circle is mapped to twice the class of the curve in the first case and to the class of the curve in the second. For the circle $y=0$ on the torus $\mathbb R^2/\mathbb Z^2$, the maps $(x,y)\mapsto(2x,y)$ and $(x,y)\mapsto(x,2y)$ show the two cases. Whether one of the circles above the curve separates the cover depends also on what the sheets do away from the curve. A nonseparating curve never has a separating circle above it. For a separating curve there are always two circles above it, and the values of the character on the two sides decide. Two copies of the surface cut along a circle, glued crosswise, give a double cover: if the circle crosses the nonseparating curve once, there is one circle above the curve, and if it is the curve itself, there are two.

- [The circles above an embedded circle in a double cover](circles-above-a-circle-in-a-double-cover.md)
- [A curve above a nonseparating curve does not separate the double cover](curves-above-a-nonseparating-curve.md)
- [Double covers with one and with two circles above a nonseparating curve](double-covers-of-a-surface-with-a-nonseparating-curve.md)
- [The two curves above a separating curve](curves-above-a-separating-curve.md)
- [Characters on the two sides of a separating curve](characters-on-the-two-sides-of-a-separating-curve.md)
- [Genus of a connected double cover of a compact surface](genus-of-a-double-cover-of-a-compact-surface.md)

These are unbranched double covers. In the genus-two surface with a separating curve between two one-holed tori, a character that is nonzero on both sides gives two pieces of genus one with two boundary circles each, joined along both circles to a surface of genus three. A character that is zero on one side gives genus three as well, but there both circles above the curve separate.
