# Π⁰₂ sets reduce to TOT, and their complements to FIN, by one function

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages, write $W_e=\mathrm{dom}(\varphi_e)$, and use many-one reductions $\le_m$ as on the page on the [emptiness index set](emptiness-index-set-is-pi01-complete.md).

**Theorem.** For every $\Pi^0_2$ set $A \subseteq \mathbb N$ there is a total computable $f$ such that, for every $x$,

$$
x \in A \implies W_{f(x)} = \mathbb N, \qquad x \notin A \implies W_{f(x)} \text{ is finite}.
$$

So $f$ reduces $A$ to the [totality index set](../../computability/undecidable-properties-of-programs/totality-problem-for-programs/total-code.md) $\mathrm{TOT}$ and $\mathbb N \setminus A$ to the [finiteness index set](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md) $\mathrm{FIN}$; that is, $x \in A \iff f(x) \in \mathrm{TOT}$ and $x \notin A \iff f(x) \in \mathrm{FIN}$ for every $x$. One may take $W_{f(x)} = \{t : \exists s > t\ P(s, x)\}$ for a computable $P$ with $x \in A \iff \exists^\infty s\ P(s, x)$.

## Depends on

- [Total codes](../../computability/undecidable-properties-of-programs/totality-problem-for-programs/total-code.md)
- [Codes with finite domain](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md)
- [The arithmetical class $\Pi_n$](is-pi.md)

## Proof depends on

- [Normal form of Π⁰₂ sets by infinitely many stages](pi02-sets-are-exists-infinitely-many.md)
- [Parametrized s-m-n theorem](../../computability/exists-computable-code.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40, the second part of the proof of Proposition 40.2, with Lemma 39.1.
