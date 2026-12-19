# Regularity of binary sums

If $L$ and $K$ are regular binary languages, then so is
$\{w \mid \exists x\in L,\ y\in K,\ \langle w\rangle_2=\langle x\rangle_2+\langle y\rangle_2\}$.
The values are natural numbers in big-endian notation. All three words may have different
lengths and arbitrary leading zeros, and the empty word represents zero.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018, Lecture 4, Exercise 11, p. 21, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for regularity of all binary representations of sums from two regular binary languages; its examples allow leading zeros and assign zero to the empty word. The exact-sum construction is proved here.
