# Containment is decidable when the right-hand automaton is unambiguous

For any `A` and
unambiguous `B`, `containmentDecider` returns true exactly when `L(A) ⊆ L(B)`. The test uses the
supplied universality procedure for unambiguous automata.

## Sources

- Barloy and Clemente, *Bidimensional Linear Recursive Sequences and Universality of Unambiguous Register Automata*, STACS 2021, Theorem 2 (containment, without guessing).
