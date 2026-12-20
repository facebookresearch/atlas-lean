# Consistency in multi-agent K

Fix a finite nonempty set $A$ of $n$ agents and a nonempty set $P$ of propositional letters. Let $\Gamma$ be any set of [basic modal formulas](../pal-formulas.md) over $A,P$.

Call $\Gamma$ **consistent** if, for each finite subset $\Delta\subseteq\Gamma$, the [Hilbert calculus](derivability.md) does not prove the negation of its conjunction:

$$
K_n\nvdash \neg\bigwedge_{F\in\Delta}F.
$$

Take the conjunction in any enumeration of $\Delta$, with a singleton giving its sole formula. For $\Delta=\varnothing$ use $\top=\neg\bot$, where $\bot$ abbreviates $p_0\land\neg p_0$ for a fixed $p_0\in P$.

A consistent $\Gamma$ is **maximal consistent** if no strictly larger set of formulas of this same language is consistent.

## Depends on

- [Formulas of public announcement logic (basic modal fragment)](../pal-formulas.md)
- [Hilbert derivability in multi-agent K](derivability.md)

## Proof depends on

None.

## Sources

- H. van Ditmarsch, J. Y. Halpern, W. van der Hoek and B. Kooi, [*An Introduction to Logics of Knowledge and Belief*](https://arxiv.org/abs/1503.00806v1), in *Handbook of Epistemic Logic*, College Publications, 2015, Definition 1.2 (p. 7, truth and falsity) and Definition 1.20 (pp. 38–39, consistency and maximality).
