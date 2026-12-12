# Promise CSP (PCSP) Dichotomy Conjecture

Is every finite-template promise constraint satisfaction problem $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ either solvable in polynomial time or NP-hard, and which property of the minion $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ separates the cases? Even approximate graph colouring, $\mathrm{PCSP}(\mathbf{K}_k, \mathbf{K}_c)$ with $3 \le k \le c$, is not fully classified.

Fix a finite relational signature and finite structures $\mathbf{A}$ and $\mathbf{B}$ of that signature with a homomorphism $\mathbf{A} \to \mathbf{B}$. The decision problem $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ takes a finite structure $\mathbf{I}$ of the same signature, promised to satisfy either $\mathbf{I} \to \mathbf{A}$ or $\mathbf{I} \not\to \mathbf{B}$, and asks which of the two holds; the cases are disjoint because homomorphisms compose. For $\mathbf{A} = \mathbf{B}$ this is the ordinary $\mathrm{CSP}(\mathbf{A})$. The complexity of $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ depends only on the minion $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ of polymorphisms, the homomorphisms $\mathbf{A}^n \to \mathbf{B}$ for $n \ge 1$.

**Conjecture (dichotomy).** For every finite signature and all finite $\mathbf{A} \to \mathbf{B}$ of that signature, $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ is in $\mathrm{P}$ or is NP-hard.

**Question (characterization).** Find a property of minions such that, assuming $\mathrm{P} \ne \mathrm{NP}$, $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ is in $\mathrm{P}$ if and only if $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ has that property.

Templates are finite and the signature is finite; infinite templates and the search version are outside this statement.

## Depends on

- [Promise constraint satisfaction PCSP(A,B) for a pair of finite templates](../satisfiability/promise-and-quantified-csp/promise-csp-of-a-template-pair.md)
- [The polymorphism minion Pol(A,B) of a promise template](../satisfiability/promise-and-quantified-csp/polymorphism-minion-of-a-promise-template.md)
- [The complexity class P](../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Bulatov and Zhuk: the CSP dichotomy theorem for finite templates](../satisfiability/finite-domain-csp-dichotomy/bulatov-zhuk-csp-dichotomy-theorem.md)
- [Barto–Bulín–Krokhin–Opršal: minion homomorphisms between polymorphism minions give log-space PCSP reductions](../satisfiability/promise-and-quantified-csp/bbko-minion-homomorphism-log-space-reduction.md)
- [Barto–Bulín–Krokhin–Opršal: it is NP-hard to (2k−1)-colour a k-colourable graph, in particular to 5-colour a 3-colourable graph](../satisfiability/promise-and-quantified-csp/bbko-np-hard-2k-minus-1-colour-k-colourable.md)

## What would settle it

A proof of the dichotomy assigns every finite template pair to $\mathrm{P}$ or to the NP-hard side, ideally through a minion condition that is decidable from $\mathbf{A}$ and $\mathbf{B}$. A refutation is a template pair whose problem is neither in $\mathrm{P}$ nor NP-hard, which can exist only if $\mathrm{P} \ne \mathrm{NP}$, so an unconditional refutation is out of reach of current methods; a conditional one, for instance an NP-intermediate PCSP under a standard assumption, would be strong evidence. Classifications of restricted families, such as Boolean symmetric templates or particular colouring pairs, do not settle it.

## Status

As of 2026-12-12, the cited sources pose the dichotomy for finite promise templates as open in the versions cited; this page does not certify its present status. For $\mathbf{A} = \mathbf{B}$ the dichotomy holds by the theorem of Bulatov and Zhuk. Brakensiek and Guruswami classify Boolean templates with symmetric relations, and Barto, Bulín, Krokhin and Opršal prove that complexity depends only on the polymorphism minion and that $(2k-1)$-colouring of $k$-colourable graphs is NP-hard.

## Sources

- L. Barto, J. Bulín, A. Krokhin and J. Opršal, "Algebraic approach to promise constraint satisfaction", *Journal of the ACM* 68(4), 2021, arXiv:1811.00970.
- J. Brakensiek and V. Guruswami, "Promise constraint satisfaction: algebraic structure and a symmetric Boolean dichotomy", ECCC TR16-183, 2016, arXiv:1704.01937 (published in *Proceedings of the 29th ACM-SIAM SODA*, 2018).
- A. Krokhin and J. Opršal, "An invitation to the promise constraint satisfaction problem", *ACM SIGLOG News* 9(3), 2022, arXiv:2208.13538v1.
