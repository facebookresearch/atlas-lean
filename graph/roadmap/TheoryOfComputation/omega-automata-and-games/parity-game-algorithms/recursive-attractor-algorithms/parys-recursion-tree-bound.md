# The recursion-tree bound for Parys's solver

Let $G$ be a loopless finite parity game with $n\ge 2$ vertices, no dead ends and positive priorities bounded by $h$. Start Parys's procedure for the player of the parity of $h$, with both size bounds equal to $n$. Put $L=2\lfloor\log_2 n\rfloor$. The number of nontrivial procedure executions, including the initial execution but excluding calls that immediately return at the empty-game or small-bound test, is at most

$$
n^L\binom{h+L}{L}-1.
$$

Parys counts executions by the priority bound and the sum of the binary logarithms of the two precision bounds, rounded down separately. The one full-precision child decreases only the priority bound; the nontrivial half-precision children also decrease the logarithmic sum. A nonempty answer removes vertices before the next iteration.

## Depends on

- [Parys's size-bounded recursive parity solver](parys-bounded-solver.md)

## Proof depends on

None.

## Sources

- P. Parys, [“Parity Games: Zielonka's Algorithm in Quasi-Polynomial Time”](https://doi.org/10.4230/LIPIcs.MFCS.2019.10), MFCS 2019, §5, p. 10:7, inequality (1), its binomial bound and the initial value of the logarithmic sum.
