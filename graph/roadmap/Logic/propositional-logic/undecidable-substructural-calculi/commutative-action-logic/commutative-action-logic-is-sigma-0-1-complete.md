# Commutative action logic is Σ⁰₁-complete and its infinitary version is Π⁰₁-complete

The equational theory of commutative action lattices is Σ⁰₁-complete, and the equational theory of commutative *-continuous action lattices is Π⁰₁-complete, as in the non-commutative case.

**Theorem (Kuznetsov).** An *action lattice* is a structure $(A; \preceq, \cdot, 0, 1, \backslash, /, \vee, \wedge, {}^*)$ in which $(A; \preceq, \vee, \wedge)$ is a lattice with least element $0$, $(A; \cdot, 1)$ is a monoid, $\backslash$ and $/$ are the residuals of $\cdot$ with respect to $\preceq$ ($b \preceq a \backslash c \iff a \cdot b \preceq c \iff a \preceq c / b$), and $a^* = \min\{b \mid 1 \preceq b \text{ and } a \cdot b \preceq b\}$; it is *commutative* if $\cdot$ is, and $*$-continuous if $a^* = \sup\{a^n \mid n \ge 0\}$ for every $a$. *Commutative action logic* $\mathbf{CommACT}$ is the set of inequations valid in all commutative action lattices, and *infinitary commutative action logic* $\mathbf{CommACT}_\omega$ the set valid in all commutative $*$-continuous action lattices; both are presented by sequent calculi, the latter with an $\omega$-rule for the star. Then:

1. derivability in $\mathbf{CommACT}_\omega$ is $\Pi^0_1$-complete (Theorems 5 and 6 of the source);
2. derivability in $\mathbf{CommACT}$ is $\Sigma^0_1$-complete (Theorem 11).

The non-commutative counterparts, action logic and infinitary action logic, have the same degrees ([logics between action logic and infinitary action logic are undecidable](../logics-between-act-and-act-omega-are-undecidable.md), and the [$\Sigma^0_1$-completeness of recursively enumerable logics between them](../re-logics-between-act-and-act-omega.md)), but the methods differ.

## Depends on

- [Action logic and infinitary action logic](../action-logic-and-infinitary-action-logic.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Commutative action lattices](commutative-action-lattice.md)
- [Star-continuous action lattices](star-continuous-action-lattice.md)
- [The infinitary calculus CommACTω](infinitary-commutative-action-logic-calculus.md)
- [The calculus CommACT](commutative-action-logic-calculus.md)

## Proof depends on

- [Myhill's characterization of creative sets](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/myhill-s-characterization-of-creative-sets.md)
- [Soundness and completeness of CommACTω for star-continuous commutative action lattices](soundness-and-completeness-of-the-infinitary-calculus.md)
- [Soundness and completeness of CommACT for commutative action lattices](soundness-and-completeness-of-the-calculus.md)
- [Derivability in CommACTω is in Π⁰₁](infinitary-commutative-action-logic/derivability-is-in-pi-0-1.md)
- [Infinite runs and derivability in CommACTω](infinitary-commutative-action-logic/infinite-runs-and-derivability.md)
- [Derivability in CommACT is recursively enumerable](derivability-in-the-calculus-is-recursively-enumerable.md)
- [Recognizability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Circular runs and halting of 3-counter machines are effectively inseparable](circular-runs-and-halting-are-effectively-inseparable.md)
- [A recursively enumerable set between two effectively inseparable sets is Σ⁰₁-complete](re-set-between-effectively-inseparable-sets-is-sigma-0-1-complete.md)

## Expansion

*Item 1.* The source settles it: membership in $\Pi^0_1$ is [Theorem 5](infinitary-commutative-action-logic/derivability-is-in-pi-0-1.md), and hardness is [Theorem 6](infinitary-commutative-action-logic/infinite-runs-and-derivability.md) applied to a particular machine $\mathcal{M}$ whose set $\overline{D}_{\mathcal{M}}$ of inputs on which it does not halt is $\Pi^0_1$-complete (Section 3.1, p. 9). The source obtains that machine from its Proposition 1, that the partial functions $f : \mathbb{N} \rightharpoonup \mathbb{N}$ computed by 3-counter machines are exactly the computable ones, which it credits to R. Schroeppel, *A two counter machine cannot calculate $2^N$*, MIT AI Memo 257, 1972, an unrefereed memo. A good expansion links pages for a [deterministic 3-counter machine](deterministic-three-counter-machines.md) whose set of inputs on which it runs forever is $\Pi^0_1$-complete, with a settled proof of the universality of 3-counter machines on unary input (leads: M. L. Minsky, *Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines*, Annals of Mathematics 74(3):437–455, 1961, and M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967, Chapters 11 and 14), for the computability of $x \mapsto (*)$, the [sequent of the machine on input $x$](sequent-of-a-counter-machine.md), and for the transitivity of many-one reducibility, which the pinned Mathlib states as `ManyOneReducible.trans`.

*Item 2.* The printed proof (pp. 24–25) obtains $\mathcal{C} \subseteq \mathcal{K}(\mathbf{CommACT}) \subseteq \mathcal{K}(\mathbf{CommACT}_\omega) = \overline{\mathcal{H}}$, where $\mathcal{K}(\mathbf{CommACT})$ is the set of machine–input pairs whose sequent $(*)$ is derivable in $\mathbf{CommACT}$ and $\mathcal{C}$ and $\mathcal{H}$ are the sets of [circular runs and halting](circular-runs-and-halting-are-effectively-inseparable.md), and applies Theorems 8 and 9. The first inclusion is Theorem 10 (p. 22): if a machine [runs circularly](circular-runs-of-counter-machines.md) on $x$, then $(*)$ is derivable in $\mathbf{CommACT}$. Its only printed proof (pp. 22–24) translates a circular derivation of $(*)$ into $\mathbf{CommACT}$, and for the cycle replaces $E^*$ with $E^k, (\bullet\Gamma) \multimap D$ in the sequent to be derived and then follows the right branch at every step (p. 24). When the cycle executes a zero test, ${\vee}L$ copies $(\bullet\Gamma) \multimap D$ into the zero-checking branch, which the proof does not treat, and that branch can end in a sequent that is not derivable; the machine that the proof of Theorem 9 builds cycles through a single zero test. A good expansion links a page for Theorem 10 with a proof that covers cycles through a zero test; the source remarks that circular proofs yield sequents derivable in $\mathbf{CommACT}$, by an adaptation to the commutative case of the matching argument of [3] (p. 18), that is, A. Das and D. Pous, *Non-wellfounded proof theory for (Kleene+action)(algebras+lattices)*, CSL 2018, LIPIcs 119, 19:1–19:18. It also links pages for the recursive enumerability of $\mathcal{H}$, for the computability of $[\ulcorner \mathcal{M} \urcorner, x] \mapsto (*)$, which with the recursive enumerability of $\mathbf{CommACT}$ and the transfer of recognizability along mapping reductions gives the recursive enumerability of $\mathcal{K}(\mathbf{CommACT})$ that Theorem 8 needs, and for the transitivity of many-one reducibility.

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023 (published online 2022), <https://doi.org/10.1093/logcom/exac008>; numbers from arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 1 (action lattices), Theorems 2, 4, 5, 6, 8, 9, 10 and 11, and Section 3.1 with Proposition 1 (3-counter machines).
