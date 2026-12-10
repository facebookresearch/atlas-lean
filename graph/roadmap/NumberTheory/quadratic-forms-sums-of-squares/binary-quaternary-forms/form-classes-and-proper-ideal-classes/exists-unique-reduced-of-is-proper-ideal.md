# The $j$-invariants of the proper ideal classes are the values $j(\tau_f)$ at reduced forms

**The $j$-invariants of the proper ideal classes are the values $j(\tau_f)$ at reduced
forms.** Let $D$ be an imaginary quadratic discriminant ($D < 0$, $D \equiv 0, 1 \pmod 4$), let
$\sqrt{D} = i\sqrt{|D|}$, and let $\mathcal{O} \subseteq \mathbb{C}$ be a subring whose underlying
set is $\mathbb{Z} + \mathbb{Z}\frac{D + \sqrt{D}}{2}$. Then for every period pair $L$ that is a
proper ideal of $\mathcal{O}$ there is exactly one integer triple $f = (a, b, c)$ that is a Gauss
reduced form ($|b| \le a \le c$, with $b \ge 0$ if $|b| = a$ or $a = c$) with
$\gcd(a, b, c) = 1$ and $b^2 - 4ac = D$ for which there exists a root $\tau_f$ of
$a\tau^2 + b\tau + c = 0$ in the upper half-plane such that both $\mathbb{Z} + \mathbb{Z}\tau_f$ is
homothetic to $L$ and $1728\, g_2(L)^3/(g_2(L)^3 - 27 g_3(L)^2) = \mathrm{jFunction}(\tau_f)$.

The uniqueness is among forms having such a root with both properties. The root of a form in the
upper half-plane is itself unique (`BinaryQuadraticForm.root_unique`).

Together with `BinaryQuadraticForm.isProperIdeal_ofTau_of_root` (each
$\mathbb{Z} + \mathbb{Z}\tau_f$ is a proper ideal), this says that as $f$ runs over the reduced
primitive forms of discriminant $D$, the values $j(\tau_f)$ are the $j$-invariants of the homothety
classes of proper $\mathcal{O}$-ideals, one form for each class. That these values are pairwise
distinct (the converse of Theorem 15.5) is not proved here.

## Sources

- the page "Form classes and proper ideal classes of an imaginary quadratic order"; Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 21, §21.7 (the correspondence of proper O-ideals with "Reduced primitive positive definite binary quadratic forms of discriminant D"), with Lecture 15, Theorem 15.5 and Definition 15.7. The deduction from `PeriodPair.exists_root_of_isProperIdeal` and `ModularGroup.exists_smul_mem_halfOpen_and_eq` is written out here.
