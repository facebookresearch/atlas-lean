# Finite descriptions of polynomial register automata

The inputs to the equivalence and functionality problems are finite descriptions, not oracles for register updates. The registers hold univariate polynomials in $\mathbb Q[x]$. A description specifies a finite ranked alphabet, a register count, finitely many states and transitions, and which states have an output. For a symbol of rank $k$ and $s$ registers, a transition gives its $k$ child states, a parent state and $s$ terms in the $ks$ child-register values. A defined output is one term in the $s$ root-register values. Terms use constants from $\mathbb Q[x]$, addition, multiplication and substitution $P\circ Q=P[x:=Q]$.

An expansion should give an effective syntax for these finite tables and terms (with each polynomial constant given by its finite list of rational coefficients), and relate their interpretation to the bottom-up output relation. The finite description must be available to an algorithm; the existence of a term representing a supplied function is not itself that description.

## Depends on

- [Bottom-up register automata over an algebra](bottom-up-register-automata-over-an-algebra.md)
- [The polynomial composition algebra](composition-algebra.md)
- [The output relation](semantics.md)

## Proof depends on

None.

## Sources

- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §2, pp. 48:3–48:5 (terms with constants, substitution and Definition 3); §4, p. 48:12 (the univariate composition algebra).
