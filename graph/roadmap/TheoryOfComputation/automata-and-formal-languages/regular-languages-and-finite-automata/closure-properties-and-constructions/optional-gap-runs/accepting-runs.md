# All accepting runs of the optional-gap automaton on a word

Return a finite set of complete edge traces from the initial state to the accepting state whose
consumed bits form exactly $w$. Distinct state choices are kept even when they read identical
labels, and the silent edge remains visible in the trace. Searching up to $|w|+1$ edges suffices
because after taking the only silent edge no run can reach its source again.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.4.1, pp. 35–37, lists and compares individual branches for two inputs. Here the finite set is computed for any word; only complete accepting branches are enumerated.
