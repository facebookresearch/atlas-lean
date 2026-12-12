# $j(\tau_f) = j(\mathfrak{a}_f)$

Let $a, b, c \in \mathbb{Z}$ with $a > 0$ and
$D = b^2 - 4ac < 0$, let $\tau$ in the upper half-plane be a root of $a\tau^2 + b\tau + c = 0$,
and let $L$ be a period pair with periods $a$ and $\frac{-b + \sqrt{D}}{2}$
($\sqrt{D} = i\sqrt{|D|}$), whose lattice is $\mathfrak{a}_f$. Then, with Mathlib's
$g_2 = 60 G_4$, $g_3 = 140 G_6$,

$$1728\,\frac{g_2(L)^3}{g_2(L)^3 - 27\,g_3(L)^2} = \frac{E_4(\tau)^3}{\Delta(\tau)}
= \mathrm{jFunction}(\tau).$$

Primitivity of $(a, b, c)$ is not needed.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 15, Theorem 15.5 (the homothety invariance, from its proof) and Definition 15.7 ("j(τ) = j([1, τ])"); the lattice $\mathfrak{a}_f$ follows the convention of the ATLAS page "Form classes and proper ideal classes of an imaginary quadratic order".
