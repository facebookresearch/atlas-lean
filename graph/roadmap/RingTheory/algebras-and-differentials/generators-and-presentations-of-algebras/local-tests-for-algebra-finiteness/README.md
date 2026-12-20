# Local tests for algebra finiteness

Let $S$ be a commutative $R$-algebra over a commutative ring. If $U\subseteq S$ generates the unit ideal and $S[1/u]$ is finitely presented over $R$ for every $u\in U$, then $S$ is finitely presented over $R$.

## Idea

A set of target elements generating the unit ideal yields a cover by principal opens. Checking each localization is a way to use different generators or relations on different pieces.

## Statements

- [Finite presentation from principal localizations (`Algebra.FinitePresentation.of_span_eq_top_target`)](finite-presentation-from-principal-localizations.md)
- [Finite type from principal localizations (`Algebra.FiniteType.of_span_eq_top_target`)](finite-type-from-principal-localizations.md) — This is the counterpart that asks for finite generators but not finite relations.
