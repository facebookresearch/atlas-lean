# Eval

Evaluate an output bit from the canonically binary-encoded output length and index,
with random access to the seed: on success it returns the output bit together with the list of
queried addresses, and it returns `none` when the fuel runs out before halting or the halted
output is not a single bit.
