# Short rational solutions of support systems

If a support system of an explicit bimatrix
game `G` has a real solution, it has a rational solution for the same outer supports. Write
`K = (9 * G.size + 8) ^ 2`. Each weight's absolute numerator and denominator use at most `K` bits
each. Each payoff level's absolute numerator uses at most `2K + 1` bits and its denominator uses
at most `2K` bits. The total size of `(x, y, u, v)` is at most `(2 * G.size + 4) * (2K + 1)`.
