# Cong Closure sound

Soundness of congruence closure for ground terms built from
constants indexed by `ℕ` and one binary function symbol `app`
(`GTerm`). Let `E` be a set of ground equalities, and interpret the
terms in a set `D`, with `f : ℕ → D` giving the constants and a
binary operation `op` on `D` giving `app` (`GTerm.eval f op`). If
the interpretation satisfies every equality of `E`, then any two
terms related by the congruence closure of `E` have the same value.
