# Strong and ordinary transcendence in a field

Let $K$ be a field equipped with an injective structure map from a commutative ring $R$. For $x\in K$, strong transcendence over $R$ in $K$ is equivalent to ordinary transcendence over $R$: no nonzero polynomial in $R[T]$ evaluates to zero at $x$. The base ring is not required to be a field.

## Sources

- The Stacks Project, *Algebra*, §10.123, [Definition 10.123.7, Tag 00PZ](https://stacks.math.columbia.edu/tag/00PZ), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the domain and fraction-field comparison immediately following the definition, specialized here to an ambient field. The polynomial test on this page uses coefficients in the injected ring.
- M. E. Alonso, T. Coquand and H. Lombardi, [*Revisiting Zariski Main Theorem from a constructive point of view*](https://arxiv.org/pdf/1602.00597v1), *Journal of Algebra* **406** (2014), 46–68; locators in the corrected arXiv:1602.00597v1 (2016): §2.2, p. 6, for the distinction between coefficients in the base and their images in the algebra.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isStronglyTranscendental_iff_of_field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/StronglyTranscendental.lean#L46 "isStronglyTranscendental_iff_of_field").
