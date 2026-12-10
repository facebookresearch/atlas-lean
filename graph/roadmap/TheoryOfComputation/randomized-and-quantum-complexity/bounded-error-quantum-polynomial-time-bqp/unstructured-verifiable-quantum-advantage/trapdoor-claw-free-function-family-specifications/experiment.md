# Experiment

The key-averaged weight of an event: the sum, over key-trapdoor pairs, of the pair's generation
probability times the program's `QuantumProgram.prob` of the event at that parameter and key, on
input the encoded unary parameter and public key; a probability for programs satisfying
`QuantumProgram.IsQPT`. The adversary receives only the unary parameter and public key. The trapdoor
is sampled with that key, but is absent from the circuit input and the event's arguments.
