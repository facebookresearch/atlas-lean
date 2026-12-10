# The class number of the order $\mathbb{Z} + f\mathcal{O}_K$ is the Gauss class number $h(f^2D)$

**The class number of the order $\mathbb{Z} + f\mathcal{O}_K$ is the Gauss class number
$h(f^2D)$.** Let $K$ be a number field with a ring homomorphism $\sigma : K \to \mathbb{C}$, let
$D < 0$ be an integer and $\delta \in K$ with $\delta^2 = D$ and $\sigma(\delta) = i\sqrt{|D|}$,
and suppose that the ring of integers (`integralClosure ℤ K`) is
$\mathcal{O}_K = \mathbb{Z} + \mathbb{Z}\,\frac{D + \delta}{2}$. Then for every positive integer
$f$ the class group of the order $O = \mathbb{Z} + f\mathcal{O}_K$
(`NumberField.orderOfConductor K f`; Mathlib's `ClassGroup`, the invertible fractional ideals of
$O$ modulo the principal ones) has $h(f^2D)$ elements, where $h$ is the Gauss class number
`MetaMathlibExt.gaussClassNumber`, the number of reduced primitive positive definite binary
quadratic forms of discriminant $f^2D$.

The hypothesis $[K : \mathbb{Q}] = 2$ of the intended statement is not needed and is dropped;
the congruence $D \equiv 0, 1 \pmod 4$, which makes $f^2D$ an imaginary quadratic discriminant, is
derived from the description of $\mathcal{O}_K$.

The proof: $\sigma(O)$ is the order $\mathbb{Z} + \mathbb{Z}\,\frac{\Delta + \sqrt{\Delta}}{2}$ of
discriminant $\Delta = f^2D$, with $\sqrt{\Delta} = i\sqrt{|\Delta|}$; the map
$\mathfrak{b} \mapsto \sigma(\mathfrak{b})$ is a bijection from $\mathrm{Cl}(O)$ onto the homothety
classes of lattices that are proper ideals of $\sigma(O)$ (a homothety between lattices in
$\sigma(K)$ has its factor in $\sigma(K)$, and every proper ideal is homothetic to the image of the
invertible ideal $\mathbb{Z}a + \mathbb{Z}\,\frac{-b + f\delta}{2}$ of a primitive form
$(a, b, c)$ of discriminant $\Delta$), and these classes are counted by
`BinaryQuadraticForm.formClasses_equiv_properIdealClasses`.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2023, Lecture 17, Lemma 17.9 (p. 4): "Then a is proper if and only if b is proper, and a is invertible if and only if b is invertible."; Theorem 17.10 (p. 4): "Then a is proper if and only if a is invertible."; Corollary 17.11 (p. 5): "The ideal class group cl(O) is the group of invertible fractional O-ideals modulo its subgroup of principal fractional O-ideals"; Theorem 17.18 (p. 9): "Let D be an imaginary quadratic discriminant. There is a unique imaginary quadratic order O with disc(O) = D". K. Conrad, *The conductor ideal of an order*, Example 2.1 (p. 2): "The orders in K are the rings Z + Zcw for c ≥ 1"; Corollary 4.4 (pp. 12–13): "For each order O in a quadratic field K, a fractional O-ideal b is invertible as a fractional O-ideal if and only if {x ∈ K : xb ⊂ b} = O." The deduction from the form correspondence is written out here.
