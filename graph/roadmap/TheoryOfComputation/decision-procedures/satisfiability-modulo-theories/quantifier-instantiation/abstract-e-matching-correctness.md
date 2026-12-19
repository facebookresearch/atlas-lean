# Soundness and completeness of the abstract E-matcher

Soundness asks whether each substitution returned by the abstract matcher is an E-match for the pattern and target. Completeness asks whether each E-match has a returned substitution congruent to it on the variables of the pattern.

## Expansion

To turn these questions into a theorem, identify a published source that specifies the initial set of substitutions for the Figure 1 matcher and establishes both directions for that initialization. De Moura and Bjørner write $\operatorname{match}(p,t,\emptyset)$ in §2.1 and refer to a technical report for the justification.

## Depends on

- [E-matching modulo ground equations](e-matching-modulo-ground-equations.md)
- [Abstract E-matching procedure](abstract-e-matching-procedure.md)

## Sources

- L. de Moura and N. Bjørner, [“Efficient E-matching for SMT Solvers”](https://leodemoura.github.io/files/ematching.pdf), CADE-21, LNCS 4603, 2007, pp. 183–198, §2.1 (the two directions, the initial argument and the reference to [18]) and Figure 1.
