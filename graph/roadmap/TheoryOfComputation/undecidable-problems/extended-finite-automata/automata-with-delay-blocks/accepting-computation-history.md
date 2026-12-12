# Accepting computation histories and legal steps

For a deterministic single-tape Turing machine $M$ and an input word $w$, an accepting computation history is a finite nonempty sequence $C_0,\ldots,C_n$ of configurations. It starts in the initial configuration on $w$, every $C_i$ with $i<n$ yields $C_{i+1}$ in one legal step, and the state in $C_n$ is the accept state.

A configuration records the state, tape contents and head position. In the word notation $u q v$, the state marker $q$ follows the tape prefix $u$ to the left of the head. The head scans the first letter of $v$, or a blank if $v$ is empty; the unrepresented tape to the right is blank. Initially the head is at the left end, the tape contains $w$ followed by blanks, and the state is the start state $q_0$. This gives the configuration $q_0 w$, also when $w$ is empty.

A legal step uses the transition for the current state and scanned symbol. It writes at the old head position, leaves the other tape cells unchanged, enters the indicated state and moves the head in the indicated direction (staying put on a left move from the left end). A halting configuration has no legal successor. A run ending in the reject state is not an accepting history, and a run that never halts has no accepting history.

## Depends on

- [The single-tape Turing machine for computation histories](computation-history-machine.md)

## Proof depends on

None.

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013, §3.1 following Definition 3.3 (configuration notation, yield relation and acceptance), and §5.1, Definition 5.5 (computation histories).
