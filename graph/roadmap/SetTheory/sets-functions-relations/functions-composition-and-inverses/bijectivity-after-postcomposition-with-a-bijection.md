# Testing bijectivity after composing with a bijection

Let $X$, $Y$ and $Z$ be sets, possibly empty. Let $g:X\to Y$ be a function and $f:Y\to Z$ a bijection. Then $f\circ g:X\to Z$ is bijective if and only if $g$ is bijective.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Function.Bijective.of_comp_iff'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Basic.lean#L355-L357).
