# Π⁰₂ sets reduce to TOT, and their complements to FIN, by one function

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages, write $W_e=\mathrm{dom}(\varphi_e)$, and use many-one reductions $\le_m$ and $\Gamma$-m-completeness as on the page on the [emptiness index set](emptiness-index-set-is-pi01-complete.md).

**Theorem.** For every $\Pi^0_2$ set $A \subseteq \mathbb N$ there is a total computable $f$ such that, for every $x$,

$$
x \in A \implies W_{f(x)} = \mathbb N, \qquad x \notin A \implies W_{f(x)} \text{ is finite}.
$$

So $f$ reduces $A$ to the [totality index set](../../computability/totality-problem-for-programs/total-code.md) $\mathrm{TOT}$ and $\mathbb N \setminus A$ to the [finiteness index set](../../computability/finiteness-problem-for-programs/finite-code.md) $\mathrm{FIN}$: $(A, \mathbb N \setminus A) \le_m (\mathrm{TOT}, \mathrm{FIN})$. One may take $W_{f(x)} = \{t : \exists s > t\ P(s, x)\}$ for a computable $P$ with $x \in A \iff \exists^\infty s\ P(s, x)$.

## Depends on

- [Total codes](../../computability/totality-problem-for-programs/total-code.md)
- [Codes with finite domain](../../computability/finiteness-problem-for-programs/finite-code.md)
- [The arithmetical class $\Pi_n$](is-pi.md)

## Proof depends on

- [A set is Π⁰₂ iff it holds at infinitely many witnesses of a computable relation](pi02-sets-are-the-infinitely-often-computable-sets.md)
- [Parametrized s-m-n theorem](../../computability/exists-computable-code.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40, the second part of the proof of Proposition 40.2, with Lemma 39.1.
