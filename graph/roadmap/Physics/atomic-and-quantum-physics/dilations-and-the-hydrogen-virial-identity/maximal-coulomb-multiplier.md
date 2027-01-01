# The Coulomb multiplier on its maximal domain

For $\gamma\in\mathbb R$ let $v_\gamma(x)=-\gamma/|x|$ for nonzero $x\in\mathbb R^3$, with $v_\gamma(0)=0$. Define the multiplication operator $V_\gamma$ on complex $L^2(\mathbb R^3,dx)$, with Lebesgue measure and functions taken up to equality almost everywhere, by

$$D(V_\gamma)=\{f\in L^2(\mathbb R^3):v_\gamma f\in L^2(\mathbb R^3)\},\qquad V_\gamma f=v_\gamma f.$$

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=270), second edition, AMS Graduate Studies in Mathematics 157 (2014), §2.2, (2.22), p. 68 and §10.2, (10.5), p. 258.
- Physlib, [`QuantumMechanics.HydrogenAtom.potential_eq`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Basic.lean#L71), for the potential function only.
- Physlib, [`QuantumMechanics.SpaceDHilbertSpace.mulOperator`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/Multiplication.lean#L85), for multiplication on the maximal domain, here with Lebesgue measure in dimension three and $v_\gamma$ viewed as complex-valued.
- Physlib, [`QuantumMechanics.SpaceDQuantumSystem.potentialOperator`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/SpaceDQuantumSystem.lean#L122), for the resulting operator on a three-dimensional hydrogen atom with coupling $k=\gamma$.
