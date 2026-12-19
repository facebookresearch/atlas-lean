# Implicational LP derives exactly the sequents that have a linear lambda construction

Take the implicational types over a set of atomic types, and the typed lambda terms over them, which are built from variables by application and abstraction. A sequent $A_1, \dots, A_n \Rightarrow B$, with $n \ge 1$, is derivable in [the implicational Lambek calculus with permutation](implicational-lambek-calculus-with-permutation.md) if and only if it has a construction in $\Lambda(\mathrm{LP})$ ([linear lambda terms and constructions](linear-lambda-terms-and-constructions.md)): a term $t$ of type $B$ such that

1. every subterm of $t$, $t$ itself included, has a free variable;
2. no subterm of $t$ has more than one free occurrence of the same variable;
3. every abstraction $\lambda x.\,s$ in $t$ has $x$ free in $s$;

and whose free variable occurrences are exactly one occurrence each of distinct variables $x_1, \dots, x_n$, with $x_i$ of type $A_i$.

Moortgat credits the theorem to van Benthem (1987), Buszkowski (1987) and Wansing (1992).

## Depends on

- [Derivability in the implicational Lambek calculus with permutation](implicational-lambek-calculus-with-permutation.md)
- [Linear lambda terms and constructions of a sequent](linear-lambda-terms-and-constructions.md)

## Proof depends on

- [Derivability in the implicational Lambek calculus with permutation](implicational-lambek-calculus-with-permutation.md)
- [Linear lambda terms and constructions of a sequent](linear-lambda-terms-and-constructions.md)
- [Term assignment for derivations in the implicational Lambek calculus with permutation](term-assignment-for-implicational-lp.md)

## Remarks

The source's claims beyond the statement above. Moortgat writes that "one is interested in the Curry-Howard mapping as a correspondence rather than an isomorphism" (Section 3, introduction, p. 19), and that "the LP regime requires every resource in a proof to be used exactly once" (Section 3.1, p. 21). On extending the correspondence beyond the implicational fragment, he writes: "For the product, one needs an auxiliary notion specifying what it means for the variables associated with the use of • to be used ‘exactly once’, cf. [Roorda 91]." (Section 3.1, footnote 2, p. 21).

## Sources

- M. Moortgat, "Categorial type logics", in J. van Benthem and A. ter Meulen (eds.), *Handbook of Logic and Language*, Elsevier and MIT Press, 1997, Chapter 2, 93–177, [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9); readable copy of the chapter: [CiteSeerX](https://citeseerx.ist.psu.edu/document?doi=05b69c5e97e77e6a07fe91b2b664fd9eccd69c2b&repid=rep1&type=pdf); numbers and pages below are those of the readable copy. Section 3.1, Proposition 3.4 (correspondence between LP proofs and $\Lambda(\mathrm{LP})$ terms for the implicational fragment, credited to van Benthem 1987, Buszkowski 1987 and Wansing 1992, p. 21), with the sentence before Definition 3.3 restricting it to the implicational fragment, and footnote 2 (p. 21); the introduction to Section 3 (p. 19) and the sentence on LP resource management before Definition 3.3 (p. 21).
