# Profinite distance

For words `u` and `v` over `A`, let `r(u, v)` be the least
cardinality of a finite monoid admitting a morphism from `A^*` onto it that takes different
values on `u` and `v`, and `r(u, v) = ∞` when there is no such monoid. The profinite distance
is `d(u, v) = 2 ^ (-r(u, v))`, read as `0` when `r(u, v) = ∞`. Here `A` may be any alphabet;
Pin defines `r` and `d` for a finite alphabet.

## Remarks

Pin introduces `r` and `d` in Section X.2.1 under the assumption "Let A be a finite alphabet." Here `A` may be any alphabet; on a finite alphabet the distance is Pin's.

## Sources

- J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of March 24, 2025, Section X.2.1 (the definitions of `r` and `d`).
