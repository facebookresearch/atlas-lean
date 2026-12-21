# Every polynomial-time language reduces to any nontrivial target

For binary languages $A,B$, assume $A\in\mathsf P$ and that $B$ is neither empty nor universal.
There exists a deterministic polynomial-time map from bitstrings to bitstrings preserving the
membership answer from $A$ to $B$. The target need not be decidable.

## Sources

- Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024, §6.5, Theorems 6.5.2 and 6.5.4, pp. 214–215, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source reduces a polynomial-time binary language to any nonempty, nonuniversal binary target by choosing a member and a nonmember. The theorem is proved here for the canonical multistack polynomial-time relation; the source does not specify this implementation.
