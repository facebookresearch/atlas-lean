# Transversal gate

Let a finite-dimensional system have a physical basis indexed by a finite set $\sigma$, and group it into subsystems indexed by a finite set $I$, the subsystem $i$ having a basis indexed by a finite set $\kappa_i$, through a bijection $e : \sigma \to \prod_{i \in I} \kappa_i$ labelling the physical basis by product basis vectors. A unitary $U$ is *transversal* for $e$ if its matrix in that product basis is a tensor product

$$U = \bigotimes_{i \in I} U_i$$

of unitaries $U_i$, each acting on subsystem $i$ only. The factors may differ, and the factorization must hold in the given labelling, not up to a permutation between subsystems.

## Remarks

Gottesman (thesis, Section 5.1; and Section 4.3 of the 2010 introduction) considers $m$ blocks of an $n$-qubit code, so $mn$ qubits, where qubit $i$ of block $\ell$ is the $i$-th qubit of that block, and calls $U$ transversal if $U = \bigotimes_{i=1}^{n} U_i$ with $U_i$ acting only on the $m$ qubits numbered $i$ in the $m$ blocks: the labelling transposes the block and site indices, and each subsystem is the $m$ qubits numbered $i$, with basis indexed by $\{0, 1\}^m$. A transversal unitary never couples two qubits of the same block, so it maps an error on one qubit to an error on the corresponding qubits of the blocks, at most one per block; this makes it fault tolerant. "Transversal $V$" usually means $V^{\otimes n}$. Permuting qubits within a block is not allowed, since composing such gates could carry two errors into one block. Preserving the code subspace is a separate condition.

Eastin and Knill use the same notion for codes on arbitrary subsystems: a transversal partition groups the subsystems into parts containing one subsystem of each block, and transversal operators couple only subsystems in the same part; for a grouping into such parts, the statement is the unitary case of their definition, and it allows any grouping.

## Sources

- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 5.1.
- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 4.3.
- B. Eastin and E. Knill, *Restrictions on transversal encoded quantum gate sets*, Phys. Rev. Lett. 102 (2009), 110502, arXiv:0811.4262, the definition of transversal operators.
