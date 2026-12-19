# Properties of limit set dynamics

A property of cellular automata is a set of rule numbers. It is a property of limit set dynamics when it depends only on the limit set together with the automaton's action on that limit set.

A one-dimensional [cellular automaton](limit-sets-and-attractors-of-cellular-automata.md) $(A^{\mathbb{Z}}, F)$ is described by its alphabet, radius and local rule, and for a fixed alphabet and radius there are finitely many local rules, so the local rules can be enumerated. Fix such an enumeration and write $\#(A^{\mathbb{Z}}, F) \in \mathbb{N}$ for the *rule number* of $(A^{\mathbb{Z}}, F)$. A *property* $\mathcal{P}$ of cellular automata is a set of rule numbers; $(A^{\mathbb{Z}}, F)$ has the property when $\#(A^{\mathbb{Z}}, F) \in \mathcal{P}$. The property is *trivial* if every cellular automaton has it or none has, and *decidable* if some algorithm, given any $(A^{\mathbb{Z}}, F)$ by its alphabet, radius and local rule, always [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether $\#(A^{\mathbb{Z}}, F) \in \mathcal{P}$; it is *undecidable* otherwise. In each clause below $(B^{\mathbb{Z}}, G)$ ranges over all one-dimensional cellular automata, its alphabet $B$ need not be $A$, and $\Omega_F$ is the limit set of $(A^{\mathbb{Z}}, F)$.

- $\mathcal{P}$ is a *property of limit sets* if $\#(A^{\mathbb{Z}}, F) \in \mathcal{P}$ and $\Omega_G = \Omega_F$ imply $\#(B^{\mathbb{Z}}, G) \in \mathcal{P}$.
- $\mathcal{P}$ is a *property of limit set dynamics* if $\#(A^{\mathbb{Z}}, F) \in \mathcal{P}$, $\Omega_G = \Omega_F$ and $G|_{\Omega_G} = F|_{\Omega_F}$ imply $\#(B^{\mathbb{Z}}, G) \in \mathcal{P}$. Every property of limit sets is a property of limit set dynamics, and the converse fails.
- $\mathcal{P}$ is a *stable property* if every $(A^{\mathbb{Z}}, F)$ with $\#(A^{\mathbb{Z}}, F) \in \mathcal{P}$ is stable.
- $\mathcal{P}$ is a *unique subshift attractor property* if $\Omega_F$ is the only subshift attractor of $(A^{\mathbb{Z}}, F)$ for every $(A^{\mathbb{Z}}, F)$ with $\#(A^{\mathbb{Z}}, F) \in \mathcal{P}$.

Neither of the last two kinds of property is required to be a property of limit set dynamics, and neither is required to be nonempty.

## Depends on

- [Limit sets, attractors and stability of cellular automata](limit-sets-and-attractors-of-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

Di Lena and Margara, Section 2, after Definition 2.4, on why Kari's theorem that every nontrivial property of limit sets is undecidable has no counterpart for limit set dynamics: "it is easy to find nontrivial properties of the limit set dynamical systems which are decidable. Consider, for example, the set of decidable properties $\mathcal{P}_n=\{\#(A^{\mathbb{Z}},F) \mid \exists x\in A^{\mathbb{Z}}, F^n(x)=x \}$. Since every $F$-periodic point is contained in the limit set, all $\mathcal{P}_n$ are properties of the limit set dynamics."

## Sources

- P. Di Lena and L. Margara, "Undecidable Properties of Limit Set Dynamics of Cellular Automata", in *26th International Symposium on Theoretical Aspects of Computer Science (STACS 2009)*, Leibniz International Proceedings in Informatics 3, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2009, pp. 337–348, doi:[10.4230/LIPIcs.STACS.2009.1819](https://doi.org/10.4230/LIPIcs.STACS.2009.1819); read as arXiv:0902.1441v1, whose numbering is used here: Section 2 (rule numbers, properties, decidability and the remark after Definition 2.4) with Definitions 2.1 and 2.4, and Definitions 3.1 and 3.2.
