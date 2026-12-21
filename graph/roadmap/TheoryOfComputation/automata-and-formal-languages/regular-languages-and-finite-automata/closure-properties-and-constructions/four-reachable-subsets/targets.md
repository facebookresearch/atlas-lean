# Successor masks for a three-state automaton with one silent edge

Number the states $0,1,2$, and encode a subset by assigning weight $2^q$ to state $q$. A silent
step is available only from zero to one. On $a$ (false) the successors of the three states are
respectively two, zero, and one; on $b$ (true) only state two moves, to either one or two.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.5, example following Theorem 2.5.2, pp. 44–45, displays the nondeterministic table with states numbered one through three. We store its targets as zero-based bit masks.
