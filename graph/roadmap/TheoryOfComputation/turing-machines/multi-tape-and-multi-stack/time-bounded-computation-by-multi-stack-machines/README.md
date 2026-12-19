# Time-bounded computation by multi-stack machines

Let $f:X\to Y$, with maps assigning a finite word to each input and each output. Neither word map must be injective or have a decoder. The types $X,Y$ and both word alphabets lie in Lean’s lowest type universe. A time-bounded implementation supplies a multi-stack machine with finitely many stack indices, program labels and internal states, decidable equality of stack indices, and a finite input-stack alphabet. It specifies input and output stacks, bijections identifying their alphabets with the given word alphabets, and a bound $t:\mathbb N\to\mathbb N$. For every $x$, start at the main label in the initial internal state, with the word for $x$ on the input stack and the other stacks empty. Within $t(n)$ bundled TM2 transitions the machine must reach the halted configuration with the word for $f(x)$ on the output stack, the initial internal state restored, and the other stacks empty. Here $n$ is the input word’s length; words are translated along the alphabet bijections. One transition executes the current label’s statement up to a jump or halt, so several stack operations can count as one transition.

## Idea

Two inputs with equally long encodings share the same time allowance, even if their computations visit different states. The bound is attached to a particular implementation.

## Statements

- [Time-bounded computation by a multi-stack machine](a-machine-and-a-bound-on-its-running-time.md) (`Turing.TM2ComputableInTime`)
