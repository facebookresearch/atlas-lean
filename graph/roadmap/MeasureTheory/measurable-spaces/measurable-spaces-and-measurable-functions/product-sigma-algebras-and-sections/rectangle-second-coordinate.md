# Section of a rectangle at a fixed second coordinate

Let $A\subseteq X$, $B\subseteq Y$ and $b\in Y$. Deciding membership of $b$ in $B$, the subset $\{x\in X:(x,b)\in A\times B\}$ is $A$ if $b\in B$ and is empty otherwise.

## Sources

- [Mathlib, `Set.mk_preimage_prod_left_eq_if`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Prod.lean#L196-L197).
- R. F. Bass, [*Real Analysis for Graduate Students*, v5.0](https://bass.math.uconn.edu/), §11.1, proof of Lemma 11.1(1), pp. 90–91 (the other coordinate follows by the same argument).
- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
