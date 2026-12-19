# Acceptance within a storage bound

Consider a Turing machine with finite control, a read-only input between end markers and finitely many two-way infinite work tapes. Each tape has one head and a finite alphabet. The input head stays between the markers, inclusive. Initially it scans the left marker, the control is in its initial state and the work tapes are blank. Given the state and scanned symbols, a step chooses among finitely many actions, or just one for a deterministic machine. An action updates the state, writes on the work tapes and moves each head at most one cell.

Let $L$ be a storage bound as a function of input length. The machine *accepts a language within storage $L$* if each word in the language of length $n$ has a finite computation reaching an accepting state with each work-tape head scanning at most $L(n)$ distinct cells, and no computation accepts a word outside the language. Storage bounds are compared up to constant factors.

The function $L$ is *measurable* if a machine with a single work tape halts on every input of length $n$ having scanned exactly $L(n)$ distinct cells on that tape, for every $n$.

## Expansion

Give the tape and transition definitions for machines with end markers and acceptance by a final state.

## Sources

- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*, Journal of Computer and System Sciences 4 (1970), pp. 178–179 (machines, acceptance, storage and measurability), <https://doi.org/10.1016/S0022-0000(70)80006-X>.
