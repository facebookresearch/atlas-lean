# Hamiltonian as a sum over term positions

For $n$ qubits and a list
$h_0, \dots, h_{m-1}$ of 2-local terms, `hamiltonian n terms` is
$\sum_{j < m} \tilde h_j$, where $\tilde h_j$ is the embedding of $h_j$ into $n$ qubits; a term
that occurs several times in the list is counted with its multiplicity.
