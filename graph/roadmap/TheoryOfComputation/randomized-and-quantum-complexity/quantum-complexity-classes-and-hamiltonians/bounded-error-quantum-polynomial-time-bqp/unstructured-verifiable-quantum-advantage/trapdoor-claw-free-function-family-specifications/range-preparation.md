# Range Preparation

A single uniform QPT procedure, on input the encoded unary parameter, key and branch,
approximates the pure range state (`rangeState`) on its m low-order qubits, for one polynomial m in
the parameter that is at most the procedure's number of qubits on that input and at least the length
of every self-delimiting encoding of a domain-codomain pair, with one nonnegative negligible bound
on squared Euclidean error for every generated key and branch. The range state has unit norm, and
the error is `sqNorm` of the amplitude difference from that state tensor a normalized ancillary
state, multiplied by a unit complex phase. Thus approximation concerns the quantum state, including
relative phases, rather than only its measurement distribution.
