# The nullable two-variable source grammar

Over the alphabet of bits, start at $A$ and use $A\to BAB\mid B\mid\varepsilon$ and
$B\to 00\mid\varepsilon$. Here $A,B$ have indices zero and one, and false represents the
terminal zero. Either occurrence of $B$ can vanish independently.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §3.4.1, p. 109, displays this input to the conversion of Theorem 3.4.2. Here productions are stored as a finite set of native context-free rules.
