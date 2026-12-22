# The trimmed deterministic automaton

Keep only the reachable subsets, numbered zero, one, two, three for masks $3,7,6,0$ respectively.
State zero starts and all states except the last accept. The last state traps both letters.
The other states follow the restricted subset table, with false meaning $a$ and true $b$.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.5, pp. 47–48, displays the remaining four-state deterministic diagram. We encode its states by four indices, keeping the empty subset rather than dropping the trap.
