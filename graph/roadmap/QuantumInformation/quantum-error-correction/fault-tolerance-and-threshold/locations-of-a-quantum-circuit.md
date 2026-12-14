# Locations of a quantum circuit

Let $W$ be a set of wires and $G$ a set of gate labels; a wire names one qubit's lifetime, not a reusable hardware slot. A *location operation* is a preparation of a wire $q$ (introducing a new qubit), a gate with a label in $G$ acting on a nonempty finite set of wires (with no bound on its arity), a wait on a wire $q$ (a qubit left idle for one time step), or a measurement of a wire $q$ (removing a qubit). Its *support* is $\{q\}$ for a preparation, a wait or a measurement, and the gate's set of wires for a gate.

A quantum circuit $C$, as a schedule of locations, consists of a number $s$ of time steps, a number $|C|$ of locations (its *size*; a multiwire gate is one location), for each location $i$ a time step $\mathrm{time}(i) \in \{0, \dots, s - 1\}$ and an operation $\mathrm{op}(i)$, and for each wire $q$ a location $\mathrm{first}(q)$ and a location $\mathrm{last}(q)$, such that for every wire $q$:

- $\mathrm{op}(i)$ is the preparation of $q$ exactly when $i = \mathrm{first}(q)$, and the measurement of $q$ exactly when $i = \mathrm{last}(q)$;
- every location $i$ whose operation has $q$ in its support satisfies $\mathrm{time}(\mathrm{first}(q)) \le \mathrm{time}(i) \le \mathrm{time}(\mathrm{last}(q))$;
- for every time step $t$ with $\mathrm{time}(\mathrm{first}(q)) \le t \le \mathrm{time}(\mathrm{last}(q))$, exactly one location $i$ has $\mathrm{time}(i) = t$ and $q$ in the support of $\mathrm{op}(i)$.

Thus every wire is prepared once and measured once, and from its preparation through its measurement, both included, it is involved in exactly one location at each time step, idle time being an explicit wait. Only the schedule and the incidence of wires are modelled; no quantum evolution or noise is part of the definition.

## Related topics

- [Consecutive locations of a quantum circuit](consecutive-locations-of-a-quantum-circuit.md)
- [Fault-tolerant simulation of a circuit and extended rectangles](fault-tolerant-simulation-and-extended-rectangles.md): fault-tolerant protocols replace each location by a gadget acting on encoded blocks, with error-correction gadgets between consecutive locations.

## Sources

- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 5.1, Definition 6 (locations and consecutive locations) and Section 5.2, Theorem 10 (the size of a circuit).
