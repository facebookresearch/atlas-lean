# Finite carry machine for affine binary arithmetic

Starting with carry $b$,
read bits least significant first. For each bit $d$ and carry $q$, emit the low bit of
$ad+q$ and retain its quotient by two in the state set $0,\ldots,\max(a,b)$.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018, Lecture 4, Exercise 8(a–c), p. 20, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for regularity under truncated increment, doubling and tripling. The finite carry machine for arbitrary natural coefficients is defined here.
