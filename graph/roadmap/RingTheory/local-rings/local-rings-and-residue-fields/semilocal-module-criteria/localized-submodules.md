# Finite generation detected on localized submodules

Let $M$ be a semimodule over a commutative semiring $R$ with identity and finitely many maximal ideals, and let $N\subseteq M$ be a subsemimodule. For each maximal ideal $\mathfrak m$, take any compatible realizations $R_{\mathfrak m}$ and $M_{\mathfrak m}$ of the ring and semimodule localizations at $R\setminus\mathfrak m$. Inside $M_{\mathfrak m}$, let $N_{\mathfrak m}$ consist of fractions with numerator in $N$. If $N_{\mathfrak m}$ is finitely generated as an $R_{\mathfrak m}$-subsemimodule for every $\mathfrak m$, then $N$ is finitely generated over $R$. No finite-generation assumption is made on the ambient $M$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (13.37), p. 81, for comparison of submodules by their maximal localizations, and Exercise (13.44), p. 82, for testing a specified generating family over a ring. The finite-generation implication for these localized subsemimodules is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.fg_of_isLocalized_maximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/Semilocal.lean#L71 "Submodule.fg_of_isLocalized_maximal").
