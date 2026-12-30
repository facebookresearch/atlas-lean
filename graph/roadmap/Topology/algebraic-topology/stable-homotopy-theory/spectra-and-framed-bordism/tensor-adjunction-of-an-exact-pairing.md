# The tensor adjunction of an exact pairing

Let $X$ and $D$ form an exact pairing in a monoidal category $\mathcal C$
with unit $I$, coevaluation $c:I\to X\otimes D$ and evaluation
$e:D\otimes X\to I$. Right tensoring by $X$ is left adjoint to right
tensoring by $D$. For objects $W,Y$ of $\mathcal C$, the natural bijection

$$
\operatorname{Hom}(W\otimes X,Y)\cong\operatorname{Hom}(W,Y\otimes D)
$$

sends $f$ to $(f\otimes 1_D)\circ(1_W\otimes c)$. Its inverse sends
$g$ to $(1_Y\otimes e)\circ(g\otimes 1_X)$, with associators and unitors
understood in both formulas.

## Sources

- Mathlib, [`CategoryTheory.tensorRightAdjunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Rigid/Basic.lean#L464-L468), with the bijection `CategoryTheory.tensorRightHomEquiv` at lines 410–428.
