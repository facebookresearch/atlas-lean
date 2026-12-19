# All prefixes have enough opening parentheses

For a binary word of opens (false) and closes (true), an initial credit $h$ makes a prefix
safe when its close count does not exceed $h$ plus its open count. Require this for every
prefix, including the whole word. The initial machine has credit zero.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §3.6.1, p. 116, characterizes nesting by the prefix condition and equality of the final counts. The initial credit is a parameter for intermediate stacks here.
