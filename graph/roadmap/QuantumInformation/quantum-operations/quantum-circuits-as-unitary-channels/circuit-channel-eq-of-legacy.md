# Circuit Channel eq of Legacy

For every well-formed legacy gate list on `v + m` qubits, `circuitChannel v m gs` agrees with
conjugating `CPTPMap.ofUnitary (UnitaryCircuit.ofLegacy gs h).eval` by `qubitSplit v m`.
