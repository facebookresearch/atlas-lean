# Mapping a closed interval between endpoint values

Let $X,Y$ be preorders and $f:X\to Y$ a function. For $a,b\in X$, suppose $f$ preserves weak inequalities between points of the interval $[a,b]=\{x:a\le x\le b\}$. Then $f(a)\le f(x)\le f(b)$ for every $x\in[a,b]$.

## Sources

- Mathlib, [`MonotoneOn.mapsTo_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/Image.lean#L33 "MonotoneOn.mapsTo_Icc").
