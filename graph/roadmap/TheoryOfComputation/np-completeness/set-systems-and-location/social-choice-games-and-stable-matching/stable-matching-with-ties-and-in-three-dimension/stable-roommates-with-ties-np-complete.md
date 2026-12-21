# STABLE ROOMMATES WITH TIES (weak stability, complete lists) is NP-complete

The STABLE ROOMMATES WITH TIES (weak stability, complete lists) decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STABLE ROOMMATES WITH TIES (weak stability, complete lists) belongs to NP](stable-roommates-with-ties-mem-np.md), and [SAT reduces to STABLE ROOMMATES WITH TIES (weak stability, complete lists)](sat-dec-poly-many-one-red-stable-roommat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STABLE ROOMMATES WITH TIES (weak stability, complete lists) decision problem](stable-roommates-with-ties-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STABLE ROOMMATES WITH TIES (weak stability, complete lists) belongs to NP](stable-roommates-with-ties-mem-np.md)
- [SAT reduces to STABLE ROOMMATES WITH TIES (weak stability, complete lists)](sat-dec-poly-many-one-red-stable-roommat.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. Ronn, "NP-complete stable matching problems", Journal of Algorithms 11 (1990), 285-304, doi:10.1016/0196-6774(90)90007-2.
- problem definitions as in Á. Cseh, R. W. Irving and D. F. Manlove, "The stable roommates problem with short lists", Theory of Computing Systems 63 (2019), 128-149, doi:10.1007/s00224-017-9810-9, Section 1.
