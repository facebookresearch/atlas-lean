# Equality of Kuratowski pairs

In Mathlib's model of Zermelo–Fraenkel sets, let $x,y,x',y'$ be sets in the same universe. Write $(x,y)$ for the [ordered pair](ordered-pair.md) $\{\{x\},\{x,y\}\}$. Then

$$(x,y)=(x',y')\quad\Longleftrightarrow\quad x=x'\ \land\ y=y'.$$

## Sources

- Mathlib, `ZFSet.pair_inj` in `Mathlib.SetTheory.ZFC.Basic` (lines 685–686 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
