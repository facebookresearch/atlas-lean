# A pattern can have exponentially many matches up to congruence

Let $a, b, c, e$ be constants, $g$ a symbol of arity $1$ and $f$ a symbol of arity $2$. Let

$$
E = \{\, g(a) = c, \ g(b) = c, \ f(c, e) = e \,\},
$$

let $T$ be the set of the subterms of the terms in $E$, and for $n \ge 1$ let

$$
p_n = f(g(x_1), f(g(x_2), \dots f(g(x_n), e) \dots )) .
$$

For the [E-graph](e-graphs-and-the-abstract-matching-procedure.md) $(E, T)$ the substitutions that E-match $p_n$ with $e$ are, up to $E$-equality of the values, exactly the $2^n$ maps $\{x_1, \dots, x_n\} \to \{a, b\}$, and no two of these are equal up to $E$-equality. So the number of matches up to congruence can be exponential in the size of the pattern, even for a fixed E-graph with seven represented terms.

## Depends on

- [E-graphs, E-matching and the abstract matching procedure](e-graphs-and-the-abstract-matching-procedure.md)

## Proof depends on

- [Ground terms that are equal to a represented term of an E-graph](ground-terms-equal-to-a-represented-term.md)

## Expansion

A good expansion lists the four classes of represented terms and applies the description of the ground terms equal to a represented term $n$ times.

## Sources

- L. de Moura and N. Bjørner, *Efficient E-matching for SMT solvers*, in Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, 183–198, <https://leodemoura.github.io/files/ematching.pdf>, Section 1 (not read; unverified), for the claim that the number of matches can be exponential.

The example is derived here.
