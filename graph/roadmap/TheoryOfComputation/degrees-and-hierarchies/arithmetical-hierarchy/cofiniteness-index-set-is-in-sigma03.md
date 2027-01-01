# The cofiniteness index set is in Σ⁰₃

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked [definition page](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md), and write $W_e=\mathrm{dom}(\varphi_e)$. For $s\in\mathbb N$ let $W_{e,s}\subseteq W_e$ be a stage-$s$ approximation of $W_e$: the relation "$m\in W_{e,s}$" is computable in $(e,m,s)$, is nondecreasing in $s$, and $m\in W_e$ if and only if $m\in W_{e,s}$ for some $s$.

**Theorem.** The set

$$
\mathrm{COF}=\{e\in\mathbb N : \mathbb N\setminus W_e\text{ is finite}\}
$$

is in $\Sigma^0_3$. In fact, for every $e$,

$$
e\in\mathrm{COF}\iff\exists n\ \forall m\ \bigl(m>n\ \to\ \exists s\ [\,m\in W_{e,s}\,]\bigr).
$$

## Remarks

The source's claims beyond the statement above. The source states that this set is $\Sigma^0_3$-m-complete, proving hardness by a moving-marker construction (Miller, 2008, Proposition 40.3 and its proof, p. 105).

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): the proof of Proposition 7.3 (printed page 20), which defines the computable stage approximations $\psi_{e,s}$ behind the sets $W_{e,s}$ that the notes use; Definition 38.1 (the arithmetical hierarchy); and the first display in the proof of Proposition 40.3 (printed page 105), $e\in\mathrm{COF}$ iff $\exists n\,\forall m>n\,\exists s\ m\in W_{e,s}$.
