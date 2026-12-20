# The cofiniteness index set is in Σ⁰₃

A computably enumerable set is cofinite exactly when some bound $n$ has the property that every larger number is eventually enumerated. This makes cofiniteness of $W_e$ a $\Sigma^0_3$ condition on the index $e$.

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked [definition page](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md), and write $W_e=\mathrm{dom}(\varphi_e)$. For $s\in\mathbb N$ let $W_{e,s}\subseteq W_e$ be a stage-$s$ approximation of $W_e$: the relation "$m\in W_{e,s}$" is computable in $(e,m,s)$, is nondecreasing in $s$, and $m\in W_e$ if and only if $m\in W_{e,s}$ for some $s$.

**Theorem.** The set

$$
\mathrm{COF}=\{e\in\mathbb N : \mathbb N\setminus W_e\text{ is finite}\}
$$

is in $\Sigma^0_3$. In fact, for every $e$,

$$
e\in\mathrm{COF}\iff\exists n\ \forall m\ \bigl(m>n\ \to\ \exists s\ [\,m\in W_{e,s}\,]\bigr).
$$

(This is the membership half of Proposition 40.3 of the notes.)

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)
- [Codes with finite domain](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md)

## Proof depends on

- [The arithmetical class $\Pi_n$](is-pi.md)
- [The pairing function is computable](computable-pair.md)
- [The first projection of the pairing function is computable](computable-unpair-fst.md)
- [The second projection of the pairing function is computable](computable-unpair-snd.md)
- [The hierarchy is closed under computable precomposition](comp-closure.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): the proof of Proposition 7.3 (printed page 20), which defines the computable stage approximations $\psi_{e,s}$ behind the sets $W_{e,s}$ that the notes use; Definition 38.1 (the arithmetical hierarchy); and the first display in the proof of Proposition 40.3 (printed page 105), $e\in\mathrm{COF}$ iff $\exists n\,\forall m>n\,\exists s\ m\in W_{e,s}$.
