# A polynomial-time reduction with prescribed yes and no outputs

Let $A$ and $B$ be Boolean predicates on finite binary words, with $A$ decidable in deterministic
polynomial time. Fix words $u,v$ such that $B(u)$ is true and $B(v)$ is false. The function $r$
that sends an accepted input of $A$ to $u$ and a rejected one to $v$ is polynomial-time computable
and satisfies $B(r(x))=A(x)$ for every input $x$. No algorithm for $B$ is required.

## Sources

- Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024, §6.5, Theorems 6.5.2 and 6.5.4, pp. 214–215, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source reduces a polynomial-time binary language to any nonempty, nonuniversal binary target by choosing a member and a nonmember. The prescribed-output implementation and its time certificate for this tape model are proved here.
