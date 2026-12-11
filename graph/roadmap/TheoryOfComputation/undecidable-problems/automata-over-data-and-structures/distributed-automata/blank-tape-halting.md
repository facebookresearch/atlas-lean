# Halting on the empty tape

The input is a deterministic Turing machine with one head and one tape, infinite to the right. It has a finite set $P$ of states with initial state $p_0$ and designated halting state $p_h$, and a finite tape alphabet $\Gamma$ with a blank symbol. For each nonhalting state and scanned symbol, the transition table specifies the next state, the symbol to write and a head move, left or right.

The head starts on the first cell with every cell blank. The question is whether the run ever reaches $p_h$. There is no input word in the instance: it is the machine description that varies.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §5, proof of Theorem 5, p. 216 (machine model, initial configuration and halting question).
