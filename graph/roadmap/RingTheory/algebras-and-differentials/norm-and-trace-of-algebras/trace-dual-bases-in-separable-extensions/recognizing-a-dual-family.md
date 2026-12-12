# Recognizing the trace-dual family by its pairings

Let $(b_i)_{i\in I}$ be a $K$-basis of a finite separable field extension $L/K$, indexed by a finite set $I$. Let $(v_i)_{i\in I}$ be any family in $L$ with the same index set. Then $v_i=b_i^\vee$ for all $i$ if and only if

$$\operatorname{Tr}_{L/K}(v_i b_j)=\delta_{ij}\qquad(i,j\in I),$$

where $b^\vee$ is the trace-dual basis and $\delta_{ij}$ is one if the indices agree and zero otherwise. No linear independence or spanning condition on the proposed family is assumed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Basis.traceDual_eq_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L596 "Module.Basis.traceDual_eq_iff").
