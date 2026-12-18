# Time-bounded computation by multi-stack machines

Fix a function $f:X\to Y$ and encoders of its inputs and outputs as finite words over given alphabets. The types $X,Y$ and both external alphabets lie in Lean’s lowest type universe. A time-bounded implementation consists of a multi-stack machine with finite sets of stack indices, program labels and internal states, decidable equality of stack indices, a finite input-stack alphabet, designated input and output stacks, and bijections identifying their alphabets with those given, a function $t:\mathbb N\to\mathbb N$, and a guarantee for each $x\in X$. Starting at its main label in its initial internal state with the encoded input on the input stack and all other stacks empty, it reaches the designated halted configuration with the encoded $f(x)$ on the output stack, the initial internal state and the other stacks empty, in at most $t(n)$ steps. Here $n$ is the encoded input length and words are translated along the alphabet bijections.

## Idea

Two inputs with equally long encodings share the same time allowance, even if their computations visit different states. The bound is attached to a particular implementation.

## Statements

- [A machine and a bound on its running time](a-machine-and-a-bound-on-its-running-time.md) (`Turing.TM2ComputableInTime`)
