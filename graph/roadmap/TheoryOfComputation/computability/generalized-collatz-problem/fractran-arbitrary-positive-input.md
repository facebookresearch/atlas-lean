# The arbitrary positive input in the Fractran reduction

The all-input direction of the reduction starts with a unary Turing machine $M$ that halts from every configuration and an arbitrary positive integer $n$. The obligation is to show that the translated Fractran program $P_M$ halts on $n$. Lemma 2.8 describes runs from configuration codes; it does not assume or show that an arbitrary $n$ is such a code.

## Expansion

The proof of Theorem 2.2 first removes pairs of prime factors from each of three groups: control primes, state primes, and the two head primes. It then analyzes the move, copy and transition fractions. An expansion must account for that argument on the whole positive integer, including any prime factors not used in the program, before invoking the simulation on configuration codes. The required conclusion is halting on $n$. An appeal to reaching a literal configuration code must justify that step even when such factors are present.

## Depends on

- [Uniform halting for unary Turing machines](unary-machine-uniform-halting.md)
- [Fractran programs](fractran-programs.md)
- [The Fractran program of a unary Turing machine](fractran-program-of-a-unary-machine.md)

## Proof depends on

- [Fractran simulation of a Turing machine step and of halting](fractran-simulation-of-configurations.md)

## Sources

- J. Endrullis, C. Grabmayer and D. Hendriks, [“Complexity of Fractran and Productivity”](https://doi.org/10.1007/978-3-642-02959-2_28), *CADE-22*, LNCS 5663 (2009), 371–387. [Author version, arXiv:0903.4366v3](https://arxiv.org/pdf/0903.4366v3#page=9), Definition 2.5 (fractions (4)–(10)), Definition 2.7, Lemma 2.8 and the proof of Theorem 2.2 on pp. 9–10.
