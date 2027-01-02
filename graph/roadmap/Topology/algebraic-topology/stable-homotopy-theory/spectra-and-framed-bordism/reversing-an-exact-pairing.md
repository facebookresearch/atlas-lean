# Reversing an exact pairing by a braiding

Let $\mathcal C$ be a braided monoidal category with unit $I$ and braiding
$\beta_{A,B}:A\otimes B\to B\otimes A$. Suppose $X,D$ form an exact pairing
with coevaluation $c:I\to X\otimes D$ and evaluation $e:D\otimes X\to I$.
Then $D,X$ form an exact pairing with coevaluation and evaluation

$$
\beta_{D,X}^{-1}\circ c:I\to D\otimes X,
\qquad e\circ\beta_{X,D}:X\otimes D\to I.
$$

## Sources

- Mathlib, [`CategoryTheory.BraidedCategory.exactPairing_swap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Rigid/Braided.lean#L80-L84).
