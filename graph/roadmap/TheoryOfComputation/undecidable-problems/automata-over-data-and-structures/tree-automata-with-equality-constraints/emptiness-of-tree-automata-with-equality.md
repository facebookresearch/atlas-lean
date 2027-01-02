# Emptiness of tree automata with arbitrary equality constraints is undecidable

When the transitions of a bottom-up tree automaton may test equality or disequality of arbitrary subterms of the current node, no algorithm decides whether the automaton accepts any tree; restricting the tests to direct subterms (siblings) restores decidability.

A *tree automaton with equality and disequality constraints* (AWEDC) over a ranked alphabet is a nondeterministic bottom-up [tree automaton](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md) whose transitions are guarded by Boolean combinations of tests $t|_p=t|_{p'}$ and $t|_p\ne t|_{p'}$, comparing the subterms of the current term $t$ at positions $p,p'$, which may lie arbitrarily deep below the node. A test that refers to a position not in $t$ makes an equality test false and a disequality test true.

A run chooses a transition for the symbol at each node. The transition takes the states assigned to the children in order, and its guard must hold on the original subtree rooted at that node. The transition's target is the state assigned to the node. A ground term is accepted if some run assigns a final state to the root.

**Theorem.** Emptiness of tree automata with arbitrary equality and disequality constraints between subterms is undecidable.

Restrictions have been proposed to regain decidability: constraints between direct subterms, i.e. siblings, for which emptiness is decidable (Bogaert and Tison), also in the unranked setting with MSO-definable sibling constraints (Karianto and Löding; Löding and Wong), and reduction automata, which bound the number of equality and disequality tests along each path of a run (Dauchet, Caron and Coquidé; Caron, Comon, Coquidé, Dauchet and Jacquemard).

## Depends on

- [Bottom-up finite tree automata](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tree certificates for binary Post correspondence](binary-pcp-tree-certificates.md)
- [PCP solvability by a first domino and a tail](../../post-correspondence-problem/pcp-iff-exists-domino-cons.md)
- [The Post correspondence problem is undecidable over the binary alphabet](../../post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)

## Expansion

The reduction from binary [Post correspondence](../../post-correspondence-problem/pcp.md) to **nonemptiness** needs two results for finite lists $P$ of binary dominoes:

- A [tree certificate](binary-pcp-tree-certificates.md) for $P$ exists if and only if $P$ has a [PCP solution](../../post-correspondence-problem/is-solution.md).
- A computable map sends $P$ to a finite description of an automaton $A_P$ with equality constraints whose language consists of exactly the certificates for $P$. This must cover the empty list, lists containing an empty word and lists in which only one letter occurs initially.

## Sources

- Christof Löding and Karianto Wong, "On Nondeterministic Unranked Tree Automata with Sibling Constraints", in *IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2009)*, LIPIcs 4, 2009, pp. 311–322, doi:[10.4230/LIPIcs.FSTTCS.2009.2328](https://doi.org/10.4230/LIPIcs.FSTTCS.2009.2328); read in the open-access LIPIcs copy at https://drops.dagstuhl.de/opus/volltexte/2009/2328/: Section 1 (introduction, the undecidability of unrestricted equality constraints and the decidable restrictions).
- The undecidability goes back to J. Mongy-Steen, *Transformation de noyaux reconnaissables d'arbres. Forêts RATEG*, PhD thesis, Université de Lille I, 1981, and is presented in H. Comon, M. Dauchet, R. Gilleron, C. Löding, F. Jacquemard, D. Lugiez, S. Tison and M. Tommasi, *Tree Automata Techniques and Applications* (TATA), open-access book, HAL hal-03367725; both cited as recalled in the source above (neither read: the TATA copy on HAL could not be retrieved).
- Subsequent direct reading: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and M. Tommasi, *Tree Automata Techniques and Applications*, 18 November 2008 edition, HAL hal-03367725v1, Chapter 4, §4.2.1, pp. 114–115 (constraints, runs and acceptance), and §4.2.3, Theorem 4.2.10 and its proof, pp. 120–121, including Figure 4.2 (undecidability and the PCP certificate format); read 23 December 2026.
