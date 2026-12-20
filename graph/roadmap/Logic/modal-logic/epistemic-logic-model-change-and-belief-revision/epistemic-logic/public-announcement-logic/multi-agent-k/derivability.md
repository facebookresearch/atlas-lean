# Hilbert derivability in multi-agent K

Fix a finite nonempty set $A$ of $n$ agents and a nonempty set $P$ of propositional letters. Formulas belong to the [basic modal fragment](../pal-formulas.md): they use only letters, negation, conjunction and $K_a$ for $a\in A$. In particular, $F\to G$ abbreviates $\neg(F\land\neg G)$.

Write $K_n\vdash F$ if there is a finite sequence of formulas ending in $F$ in which every line has one of the following justifications:

- **Propositional axiom.** Start with a classical propositional tautology. Replace each schematic variable throughout by a basic modal formula, using the same replacement at every occurrence of that variable.
- **Distribution.** For any $a\in A$ and formulas $G,H$, use

    $$
    K_a(G\to H)\to (K_aG\to K_aH).
    $$

- **Modus ponens.** Write $H$ if $G$ and $G\to H$ both occur earlier.
- **Necessitation.** Write $K_aG$ for any $a\in A$ if $G$ occurs earlier.

There are no premises, so necessitation applies only to theorems. There are no additional axioms for individual agents or for interactions between agents.

## Depends on

- [Formulas of public announcement logic (basic modal fragment)](../pal-formulas.md)

## Proof depends on

None.

## Sources

- H. van Ditmarsch, J. Y. Halpern, W. van der Hoek and B. Kooi, [*An Introduction to Logics of Knowledge and Belief*](https://arxiv.org/abs/1503.00806v1), in *Handbook of Epistemic Logic*, College Publications, 2015, Definition 1.1 (p. 7), Definitions 1.15–1.16 and Example 1.6 (pp. 32–34), and Definition 1.18 (p. 35, notation for the number of agents).
- J. Y. Halpern and Y. Moses, [*A guide to completeness and complexity for modal logics of knowledge and belief*](https://www.cs.cornell.edu/home/halpern/papers/guide.pdf), *Artificial Intelligence* 54 (1992), authors' version of October 2, 1996, §2.1 (p. 3, the implication abbreviation used here).
