# Every Σ⁰₃ set many-one reduces to the index set of computable c.e. sets

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages, write $W_e=\mathrm{dom}(\varphi_e)$, and use many-one reductions $\le_m$ and $\Gamma$-m-completeness as on the page on the [emptiness index set](emptiness-index-set-is-pi01-complete.md).

**Theorem.** For every $\Sigma^0_3$ set $A \subseteq \mathbb N$,

$$
A \le_m \mathrm{REC} = \{e \in \mathbb N : W_e \text{ is computable}\}:
$$

there is a total computable $f$ with $x \in A \iff W_{f(x)}$ computable, for every $x$.

## Remarks

The source's claims beyond the statement above. Miller proves it by modifying the moving-marker construction of [the cofiniteness index set](cofiniteness-index-set-is-sigma03-complete.md): "To see that it is m-complete, use a moving marker argument as above. Just add an additional reason to bump the $e$th marker to make sure that if $B_x$ is coinfinite, then for each $e$ $\psi_e(e)\downarrow \to \psi_{e,p_e}(e)\downarrow$ (display set inline). This guarantees that if $B_x$ is coinfinite, then $K \le_T B_x$." (proof of Proposition 40.4), where $\psi$ is the notes' numbering, $p_e$ the final position of the $e$-th marker and $K = \{e : \psi_e(e)\downarrow\}$ (Example 7.6).

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../computability/exists-computable-code.md)
- [The cofiniteness index set is Σ⁰₃-complete](cofiniteness-index-set-is-sigma03-complete.md)
- [The halting set](../turing-reducibility/halting-set.md)
- [The halting set is not Turing reducible to a decidable set](../turing-reducibility/not-turing-reducible-halting.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40, the second part of the proof of Proposition 40.4, which modifies the proof of Proposition 40.3, and Example 7.6 (the set $K$).
