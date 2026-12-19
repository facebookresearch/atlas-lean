# Reductions to a fixed nontrivial language in polynomial time characterize P

Fix a binary language $B$ that has both a member and a nonmember and admits a deterministic
polynomial-time decider. For any binary language $A$, there is a polynomial-time many-one
reduction from $A$ to $B$ exactly when $A$ belongs to $\mathsf P$.

## Sources

- Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024, §6.5, Theorems 6.5.2 and 6.5.4, pp. 214–215, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source reduces a polynomial-time binary language to any nonempty, nonuniversal binary target by choosing a member and a nonmember. The equivalence when the target also belongs to $\mathsf P$ is proved here by combining the two textbook implications.
