# Public randomness equalizes protocol error along input orbits

Suppose a finite group acts on each party's input space and the Boolean target is unchanged
when the same group element acts on both inputs. For any protocol with a finite nonempty
uniform public seed, there is a protocol with one additional independent uniform group
element and exactly the same maximum depth. Its pointwise error probability equals the
mean old error over simultaneous group translates of that input. Consequently its error is
constant along each orbit, with no assumption that different orbits have the same error.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
