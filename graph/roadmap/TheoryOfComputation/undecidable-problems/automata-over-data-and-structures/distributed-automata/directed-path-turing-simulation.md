# Simulating a Turing machine along a directed path

From a deterministic one-head, one-tape Turing machine $M$ with a right-infinite, initially blank tape and a designated halting state, one can effectively construct a distributed automaton $A_M$ over unlabeled directed graphs. The machine reaches its halting state if and only if $A_M$ accepts some finite directed path pointed at its last vertex. Acceptance means that this vertex visits an accepting state in some synchronous round.

## Proof sketch

Communication goes only forward along the path, even though the tape head can move in either direction. Kuusisto and Reiter use vertex $v_t$ for **time** $t$ of the machine. Its successive local states read out the tape configuration at that time, cell by cell from left to right. A cell under the head carries both the scanned symbol and the machine state.

The first vertex reads out the initial head on a blank cell and then blanks forever. Each later vertex waits until its predecessor has a two-cell head start. The predecessor's three most recent cell entries then give the left neighbor, the cell itself and the right neighbor needed to compute the new cell entry. A vertex accepts when the cell it reads out carries the halting state.

## Depends on

- [Halting on the empty tape](blank-tape-halting.md)
- [Distributed automata, directed paths and acceptance](distributed-automata.md)

## Proof depends on

None.

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §5, proof of Theorem 5 and Figure 1, pp. 216–217.
