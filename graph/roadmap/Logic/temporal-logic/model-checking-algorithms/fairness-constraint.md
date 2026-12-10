# Fairness Constraint

The three kinds of LTL fairness constraint over propositional formulas.

- `unconditional C` takes one propositional response `C`: `C` must hold infinitely often.
- `strong B C` takes a propositional guard `B` and response `C`: if `B` holds infinitely
  often then `C` must hold infinitely often.
- `weak B C` takes a propositional guard `B` and response `C`: if `B` holds eventually
  always then `C` must hold infinitely often.

Strong and weak constraints are distinct constructors.
