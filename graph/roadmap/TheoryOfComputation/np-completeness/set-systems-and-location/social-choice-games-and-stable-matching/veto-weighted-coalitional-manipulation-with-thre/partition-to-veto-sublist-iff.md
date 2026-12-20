# The PARTITION gadget

Let `K = ks.sum`. Before manipulation, the target receives `K`
vetoes and each opponent receives one. The list `ks` has a partition exactly when some sublist
of the doubled weights has sum `x` satisfying both `K < 1 + x` and `K < 1 + (2 * K - x)`.
Repeated and zero entries are distinct manipulators.
