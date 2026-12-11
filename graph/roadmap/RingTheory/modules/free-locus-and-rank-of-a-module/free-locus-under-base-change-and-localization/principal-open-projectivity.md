# Freeness at all primes of a principal open tests projectivity after localization

Let $M$ be a finitely presented module over a commutative ring $R$ with identity. For $f\in R$ put $D(f)=\{\mathfrak p\in\operatorname{Spec}R:f\notin\mathfrak p\}$. Write $R_f$ and $M_f$ for localization at the powers of $f$. Then

$$D(f)\subseteq U_R(M)\quad\Longleftrightarrow\quad M_f\text{ is projective over }R_f,$$

where $U_R(M)$ consists of the primes at which the stalk is free. The right side does not ask for one basis of $M_f$ over all of $D(f)$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (13.51)(1), (3)–(5), p. 83, for projectivity and local freeness of finite rank over a ring.
- James S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Theorem 12.6(a)–(c), p. 53, for projectivity and local criteria for finitely generated or finitely presented modules as specified there. The displayed principal-open formulation is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.basicOpen_subset_freeLocus_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/FreeLocus.lean#L161 "Module.basicOpen_subset_freeLocus_iff").
