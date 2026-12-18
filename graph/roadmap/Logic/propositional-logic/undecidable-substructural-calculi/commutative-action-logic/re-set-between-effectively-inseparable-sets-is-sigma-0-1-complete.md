# A recursively enumerable set between two effectively inseparable sets is Σ⁰₁-complete

If a recursively enumerable set contains one of two recursively enumerable, effectively inseparable sets and is disjoint from the other, then it is $\Sigma^0_1$-complete.

**Theorem (Kuznetsov).** Let $A$, $B$ and $K$ be recursively enumerable sets of natural numbers such that $A$ and $B$ are [effectively inseparable](effectively-inseparable-sets.md), $A \subseteq K$ and $K \cap B = \varnothing$. Then $K$ is [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-complete.md): every recursively enumerable set many-one reduces to $K$.

## Depends on

- [Effectively inseparable sets](effectively-inseparable-sets.md)
- [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-complete.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Myhill's characterization of creative sets](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/myhill-s-characterization-of-creative-sets.md)

## Expansion

The printed proof (p. 20) shows that $K$ is creative in the source's sense: recursively enumerable, with a partial computable $h$ such that $W_u \cap K = \varnothing$ implies that $h(u)$ is defined and lies outside $W_u \cup K$. Up to the numbering, these are the [creative sets](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/creative.md), whose complement is [productive](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/productive.md), with the numbering $W_u$ of [effectively inseparable sets](effectively-inseparable-sets.md), by 3-counter machines, in place of the [standard enumeration](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md). The proof takes $h(u) = f(v, g(u))$, where $K = W_v$, $f$ witnesses effective inseparability, and $g$ is a total computable function with $W_{g(u)} = W_u \cup B$, which the source asserts without proof, and then applies Myhill's theorem in the form of its Theorem 7, citing J. Myhill, *Creative sets*, Zeitschrift für mathematische Logik und Grundlagen der Mathematik 1:97–108, 1955. [Myhill's characterization of creative sets](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/myhill-s-characterization-of-creative-sets.md) states the theorem for a total recursive function and the standard enumeration. A good expansion links pages for the function $g$, for the agreement of the numbering by 3-counter machines with the standard enumeration, which rests on the universality of 3-counter machines on unary input (Proposition 1 of the source, credited to R. Schroeppel, *A two counter machine cannot calculate $2^N$*, MIT AI Memo 257, 1972, an unrefereed memo) and an s-m-n step, and for Myhill's theorem with a partial productive function, which the declaration `Cslib.CreativeCompleteWanted.creative_complete` states for the standard enumeration. H. Rogers, *Theory of Recursive Functions and Effective Computability*, MIT Press, 1987, which the source cites for this subsection, is a lead.

## Remarks

The source's claims beyond the statement above. The source equates the two notions in its Theorem 7, credited to Myhill: every recursively enumerable set many-one reduces to a creative set $K$, which the source restates as the $\Sigma^0_1$-completeness of every creative set (p. 20).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 4.2, Theorem 8 and its proof, Definition of creative sets and Theorem 7, p. 20.
