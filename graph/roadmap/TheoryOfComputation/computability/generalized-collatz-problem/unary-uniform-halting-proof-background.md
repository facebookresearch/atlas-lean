# Proof background for uniform halting of unary Turing machines

The source problem in the Fractran reduction concerns halting from every configuration of a Turing machine. Halting on every input supplied in the initial state is a different problem.

## Expansion

The proof has two sources to account for: Herman's uniform-halting result for Turing machines, and the passage to the unary tape alphabet described immediately after Theorem 2.4 of Endrullis, Grabmayer and Hendriks. In that passage, tape symbols are represented by equal-length blocks of zeros and ones. The configuration quantifier in the target problem ranges over all states and finitely supported binary tapes, not just over the images of initialized inputs.

## Depends on

- [Uniform halting for unary Turing machines](unary-machine-uniform-halting.md)

## Proof depends on

None.

## Sources

- J. Endrullis, C. Grabmayer and D. Hendriks, [“Complexity of Fractran and Productivity”](https://doi.org/10.1007/978-3-642-02959-2_28), *CADE-22*, LNCS 5663 (2009), 371–387. [Author version, arXiv:0903.4366v3](https://arxiv.org/pdf/0903.4366v3#page=7), Section 2, Theorem 2.4, its attribution and the following paragraph.
- G. T. Herman, “Strong computability and variants of the uniform halting problem”, *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 17 (1971), 115–131, cited there as reference 7.
