# Residually finite group

A group $G$ is **residually finite** if the intersection of all its normal subgroups of finite index is trivial.

**Remark (not part of the linked definition).** Equivalently, for every $g\ne e$ in $G$ there are a finite group $Q$ and a homomorphism $\varphi:G\to Q$ with $\varphi(g)\ne e$. In the forward direction take the quotient by a finite-index normal subgroup not containing $g$; in the reverse direction use the kernel of $\varphi$.

## Background

- [Free groups are residually finite](../../free-groups/residual-properties-of-free-groups/free-groups-residually-finite.md): free groups are residually finite.
- [Malcev's theorem on linear groups](../../linear-groups/malcev-residually-finite.md): finitely generated linear groups are residually finite.
- [Malcev's theorem: finitely generated residually finite groups are Hopfian](../../presentations-and-decision-problems/finite-generation-and-presentation/residually-finite-groups-hopfian.md): finitely generated residually finite groups are Hopfian.

## Sources

- At the Mathlib revision below, the finite-quotient criterion follows from `Group.exists_finiteIndexNormalSubgroup_notMem` (using the finite quotient by that subgroup) and `Group.residuallyFinite_of_forall_exists_finite_monoidHom`, both in `Mathlib.GroupTheory.ResiduallyFinite`.
- Mathlib, [`Group.ResiduallyFinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/ResiduallyFinite.lean#L33 "Group.ResiduallyFinite").
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Appendix B, Exercise sheet 6 (May 31, 2022), Exercise 2 (definition).
