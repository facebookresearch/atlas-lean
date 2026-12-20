# The displayed deterministic transition on all eight subset masks

From an arbitrary subset of the three original states, consume $a$ (false) or $b$ (true) and
take the silent closure of the result. The input subset is not silently closed first. Bit $q$
of the returned mask records membership of state $q$. This includes the four unreachable rows.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.5, p. 46, displays both columns of the subset transition table. We order its rows by the binary mask, not by the order of the subsets on the printed page.
