# Acceptance operator

For an input `x`, a witness register of `m` qubits, `a` ancilla
qubits and a gate list `gs` on `|x| + m + a` qubits, the operator `Q_x = E_x† U† Π U E_x` on the
witness register, where `E_x` is the witness embedding, `U` the circuit matrix and `Π` the
accepting projector.
