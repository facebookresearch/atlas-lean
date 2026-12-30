# Composition of encoded circuits

Let $N\ge 0$ be an integer. For a finite list $C$ of encoded two-qubit gates,
write $T_C$ for [circuit application](../time-and-space-complexity-classes/apply-circuit.md)
on $\mathbb C^{2^N}$, in list order, with the empty list acting as the identity.
For any two such lists $C,D$, let $C\mathbin{+\!+}D$ denote their concatenation,
with $C$ first. For every $\psi\in\mathbb C^{2^N}$,

$$
T_{C\mathbin{+\!+}D}(\psi)=T_D(T_C(\psi)).
$$

The gates need not be well-formed: neither unitarity nor bounds on the encoded
qubit positions are required.
