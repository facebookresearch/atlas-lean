# Cook's theory PV of polynomial-time reasoning

$\mathsf{PV}$ (written $\mathsf{PV}_1$ for its first-order form) is the bounded-arithmetic theory of polynomial-time reasoning: its language has a function symbol for every polynomial-time algorithm, defined through Cobham's recursion, and it is a universal theory whose induction is limited to polynomial-time predicates.

The language $\mathcal{L}_{\mathsf{PV}}$ contains a function symbol for each polynomial-time function $f \colon \mathbb{N}^k \to \mathbb{N}$; these symbols and their defining equations are introduced inductively following Cobham's characterization of the polynomial-time functions. Cook's original $\mathsf{PV}$ is an equational theory; its first-order conservative extension $\mathsf{PV}_1$ (the theory meant by $\mathsf{PV}$ in current usage) has as axioms universal sentences containing all equations provable in equational $\mathsf{PV}$, together with axioms replacing induction for open formulas (an induction scheme simulating binary search). It proves induction for quantifier-free formulas, that is, for polynomial-time predicates, and it admits an axiomatization in which every axiom has the form $\forall \vec{x}\, \phi(\vec{x})$ with $\phi$ quantifier-free, so $\mathsf{PV}$ is a universal theory. Its intended model is $\mathbb{N}$ with the standard interpretation.

## Context

Despite its weak axioms, $\mathsf{PV}$ formalizes the Cook–Levin theorem, resolution lower bounds and the PCP theorem, and $\mathsf{PV}$ is essentially equivalent to Buss's $\mathsf{T}^0_2$ under a suitable vocabulary. Because it is universal, the Herbrand and KPT witnessing theorems apply to it directly and turn proofs of $\forall\exists$ and $\forall\exists\forall$ sentences into polynomial-time algorithms or interactive student–teacher protocols. The classes $\Sigma^b_i$ of bounded formulas, which define over $\mathbb{N}$ exactly the levels $\Sigma^p_i$ of the polynomial hierarchy, are treated in [Bounded quantifier hierarchy and the polynomial hierarchy](../../../../../Logic/proof-theory/proof-complexity/extended-frege-and-bounded-arithmetic/bounded-arithmetic-foundations/bounded-quantifier-hierarchy-and-ph.md).

## Depends on

- [Polynomial time on multi-tape machines](../../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

None.

## Sources

- Igor C. Oliveira, "SIGACT News Complexity Theory Column 124: Meta-Mathematics of Computational Complexity Theory", *ACM SIGACT News* 56(1), 2025, DOI 10.1145/3726856.3726862, arXiv:2504.04416v1 (Section 2.2.1 on PV and Section 2.2.2 on the bounded-formula hierarchy).
- Ján Pich and Rahul Santhanam, "Strong Co-Nondeterministic Lower Bounds for NP Cannot be Proved Feasibly", *STOC* 2021, DOI 10.1145/3406325.3451117 (Section 2.1, Bounded arithmetic, in the authors' full version of March 2021, <https://users.ox.ac.uk/~coml0742/papers/stoc-final.pdf>).
