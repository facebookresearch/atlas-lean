# Containment of constant-free Datalog queries is undecidable on finite and on arbitrary structures

Whether one constant-free Datalog query is contained in another is undecidable, both when containment is required on all finite structures and when it is required on all structures.

**Theorem (Shmueli; ten Cate and Segoufin).** For a finite relational vocabulary $\sigma$ and [constant-free Datalog queries](datalog-queries-on-arbitrary-structures.md) $q_1 = (\Pi_1, R_1)$ and $q_2 = (\Pi_2, R_2)$ over $\sigma$ whose output relations $R_1$ and $R_2$ have the same arity, $q_1$ is *contained in $q_2$ on a class $K$ of structures* when $q_1(\mathcal A) \subseteq q_2(\mathcal A)$ for every $\sigma$-structure $\mathcal A$ in $K$. Then the set of triples $(\sigma, q_1, q_2)$ such that $q_1$ is contained in $q_2$ on the class of finite structures is not decidable, and the set of triples $(\sigma, q_1, q_2)$ such that $q_1$ is contained in $q_2$ on the class of all structures is not decidable.

The page assumes that the variables are $x_0, x_1, \dots$, that relation symbols are taken from a fixed set containing infinitely many symbols of each arity, and that the triples $(\sigma, q_1, q_2)$ are coded by natural numbers through a coding computable in both directions: the code of a triple is computable from the triple, and from a number one can compute whether it codes a triple and, if it does, the triple. A set of triples is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states, in the proof of its Theorem 7.2: "It was shown in [43] that the containment problem for Datalog is undecidable on finite structures and on arbitrary structures (the result is only stated in [43] for finite structures, but the proof applies to any class of structures that contains all encodings of finite strings, under some encoding)." (p. 44). Its reference [43] is O. Shmueli, "Equivalence of datalog queries is undecidable", *Journal of Logic Programming* 15(3):231–241, 1993. The source works over relational vocabularies: "We consider relational structures. A relational schema is a finite set of relation symbols fixing an arity to each relation." (p. 3). The page reads its Datalog queries as constant-free and takes their computation on arbitrary structures from the linked page, since the source defines neither.

The source fixes no set of variables, supply of relation symbols or coding of instances; the page adds the variables $x_0, x_1, \dots$, the supply of symbols and the coding above.

## Depends on

- [Constant-free Datalog queries on arbitrary structures](datalog-queries-on-arbitrary-structures.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

No page holds a proof. The source attributes the result to Shmueli's paper, which states it for finite structures, and says that its proof applies to every class of structures containing all encodings of finite strings; Shmueli's paper was not read. A good expansion states the reduction that proves the result for constant-free queries, on finite structures and on all structures, and links the undecidable problem it reduces from.

Leads. Arenas, Barceló, Libkin, Martens and Pieris prove undecidability of containment on finite databases (Theorem 38.3, p. 346) by turning a context-free grammar into a Datalog query over binary relations whose rules contain no constants (p. 348); containment of two grammars holds exactly when containment of their queries does (Proposition 38.8, p. 350), for grammars without empty productions whose start symbol occurs on no right-hand side, under which restriction they state that containment of grammars "remains undecidable" (p. 347). The existing page [Containment of Datalog queries is undecidable](../../../ComputerScience/databases/datalog/containment-of-datalog-queries-is-undecidable.md) states the problem for Datalog queries whose rule bodies may contain constants, on finite databases, and [Inclusion of context-free languages is undecidable](../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-language-le.md) states the grammar problem without that restriction. Abiteboul, Hull and Vianu reduce from the same grammar problem with programs whose rules contain constants (Theorem 12.5.5, p. 303).

## Sources

- B. ten Cate and L. Segoufin, "Unary negation", *Logical Methods in Computer Science* 9(3), paper 25, 2013, pp. 1–46, doi:[10.2168/LMCS-9(3:25)2013](https://doi.org/10.2168/LMCS-9(3:25)2013); read in [arXiv:1309.2069v2](https://arxiv.org/abs/1309.2069v2), whose header carries the journal's volume, page range and publication date and whose page numbers are used: Section 2, p. 3 (relational structures), and Section 7.3, the proof of Theorem 7.2, p. 44.
- O. Shmueli, "Equivalence of Datalog queries is undecidable", *Journal of Logic Programming* 15(3) (1993) 231–241, doi:[10.1016/0743-1066(93)90040-N](https://doi.org/10.1016/0743-1066(93)90040-N); cited by the first source, not read.
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Theorem 38.3 and its proof, Proposition 38.8 (pp. 346–350).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 12.5.5 (p. 303).
