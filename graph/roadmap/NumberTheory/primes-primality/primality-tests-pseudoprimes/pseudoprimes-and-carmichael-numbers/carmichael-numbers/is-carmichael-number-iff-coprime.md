# Equivalent base conditions for Carmichael numbers

For a natural number $n$, the following are equivalent:

1. $n>1$, $n$ is not prime, and $a^n\equiv a\pmod n$ for every natural number $a$.
2. $n>2$ and $n$ is a Fermat pseudoprime to every natural base $b$ coprime
   to $n$: $n$ is not prime and $n\mid b^{n-1}-1$ for each such $b$.
3. $n>1$, $n$ is not prime, and $a^{n-1}\equiv1\pmod n$ for every integer $a$
   coprime to $n$, including negative bases.

## Depends on

- [Carmichael numbers](is-carmichael-number.md).
- [Carmichael numbers in the coprime-base convention](is-carmichael.md).

## Proof depends on

- [Korselt's criterion](is-carmichael-number-iff-korselt.md) and its coprime-base formulation, `Nat.isCarmichael_iff_korselt` in Mathlib.

## Expansion

The equivalences to formalize are those between the two natural-number
predicates and between the natural and integer coprime-base conditions.

## Sources

- For the all-base definition: `Nat.IsCarmichaelNumber` in `MathlibExt.NumberTheory.CarmichaelNumber`.
- For the coprime-base and Fermat test conventions: `Nat.IsCarmichael` in `Mathlib.NumberTheory.CarmichaelNumber` and `Nat.ProbablePrime` and `Nat.FermatPsp` in `Mathlib.NumberTheory.FermatPsp`.

The equivalence is derived here.
