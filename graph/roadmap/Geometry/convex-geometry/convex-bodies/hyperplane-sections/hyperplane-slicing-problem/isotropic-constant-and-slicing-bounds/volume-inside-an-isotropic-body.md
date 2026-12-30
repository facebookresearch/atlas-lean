# Volume retained by fitting a nearby body inside an isotropic body

Let $K,T\subseteq\mathbb R^n$ be convex bodies, where $n\ge 1$ is an integer and $K$ is in isotropic position. Let $t\ge 1$ be real. If the geometric distance up to translation and dilation satisfies $d(K,T)<1+t/\sqrt n$, then there are $r>0$ and $z\in\mathbb R^n$ such that $S=rT+z$ satisfies

$$
S\subseteq K,\qquad
\operatorname{vol}_n(S)>\left(1+\frac{t}{\sqrt n}\right)^{-n}\ge e^{-t\sqrt n}.
$$

Here $\operatorname{vol}_n$ is Lebesgue volume, with $\operatorname{vol}_n(K)=1$. The placement of $T$ uses no rotation or other linear change of shape.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../is-convex-body.md)
- [Isotropic position of a convex body](isotropic-position-convex-body.md)
- [Geometric distance up to translation and dilation](geometric-distance-up-to-translation-and-dilation.md)

## Proof depends on

- [Haar measure of a dilate](../../../../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md)
- [Linear lower bound for the exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)

## Sources

- B. Klartag, *On convex perturbations with a bounded isotropic constant*, *Geom. Funct. Anal.* **16** (2006), 1274–1290, §4, Lemma 4.2, (38)–(42), p. 14 (author's pagination) (not read; unverified).
- Mathlib 4.36.0, `MeasureTheory.measure_preimage_add_right`, `MeasureTheory.Measure.addHaar_smul` and `Real.add_one_le_exp`.
