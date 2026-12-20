# Lipschitz maps with a fixed constant

Let $X,Y$ be extended pseudometric spaces and let $K$ be a finite nonnegative real number. A map $f:X\to Y$ is Lipschitz with constant $K$ if for all $x,y\in X$ the extended distances satisfy $d_Y(f(x),f(y))\le K\,d_X(x,y)$. Infinite distances are allowed, with $0\cdot\infty=0$.

## Idea

The same constant must work for every pair of points. In an ordinary metric space this bounds how far the outputs can move when the inputs move a known distance.

## Statements

- [A uniform upper bound on distance distortion (`LipschitzWith`)](a-uniform-upper-bound-on-distance-distortion.md)

## In Mathlib

- [For finite-valued pseudometrics the test is the usual real distance inequality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Lipschitz.lean#L44 "lipschitzWith_iff_dist_le_mul")
- [A Lipschitz map between pseudometric spaces sends Cauchy sequences to Cauchy sequences](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/MetricSpace/Lipschitz.lean#L29 "LipschitzWith.cauchySeq_comp")
