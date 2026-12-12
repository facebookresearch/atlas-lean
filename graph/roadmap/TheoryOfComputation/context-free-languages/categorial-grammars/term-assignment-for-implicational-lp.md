# Term assignment for derivations in the implicational Lambek calculus with permutation

Use the implicational types and the rules of [the implicational Lambek calculus with permutation](implicational-lambek-calculus-with-permutation.md), and the typed lambda terms of [linear lambda terms and constructions](linear-lambda-terms-and-constructions.md) over these types. An *annotated sequent* $x_1 : A_1, \dots, x_n : A_n \Rightarrow t : B$ has $n \ge 1$, pairwise distinct variables $x_i$ with $x_i$ of type $A_i$, and a term $t$ of type $B$. Write $u[t/x]$ for the result of substituting the term $t$ for the variable $x$ in the term $u$.

The term assignment decorates derivations with annotated sequents by the following rules, in which $\Gamma, \Delta$ are finite sequences of annotated types $x : A$, possibly empty, every sequent in a rule has a nonempty antecedent, and the antecedent variables of every sequent are pairwise distinct:

- axiom: $x : A \Rightarrow x : A$;
- cut, which substitutes: from $\Gamma \Rightarrow t : A$ and $x : A, \Delta \Rightarrow u : B$ infer $\Gamma, \Delta \Rightarrow u[t/x] : B$;
- permutation, which leaves the term unchanged: from $\Gamma, x : A, y : B, \Delta \Rightarrow t : C$ infer $\Gamma, y : B, x : A, \Delta \Rightarrow t : C$;
- left implication, which substitutes an application: from $\Delta \Rightarrow t : A$ and $\Gamma, x : B \Rightarrow u : C$ infer $\Gamma, \Delta, y : A \to B \Rightarrow u[y(t)/x] : C$;
- right implication, which abstracts: from $\Gamma, x : A \Rightarrow t : B$ infer $\Gamma \Rightarrow \lambda x.\,t : A \to B$.

Erasing the variables and terms from such a decorated derivation gives a derivation of $A_1, \dots, A_n \Rightarrow B$ by the rules of the calculus, and the decorated derivation of $x_1 : A_1, \dots, x_n : A_n \Rightarrow t : B$ computes the term $t$ from the input variables $x_i$.

## Depends on

- [Derivability in the implicational Lambek calculus with permutation](implicational-lambek-calculus-with-permutation.md)
- [Linear lambda terms and constructions of a sequent](linear-lambda-terms-and-constructions.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Moortgat writes, of the term assignment for $\mathrm{LP}$ with $\to$ and the product: "The terms for cut-free proofs are in β-normal form: the principal Cut Elimination step replaces a redex by its contractum." (Section 3.1, after Definition 3.5).

## Sources

- M. Moortgat, "Categorial type logics", in J. van Benthem and A. ter Meulen (eds.), *Handbook of Logic and Language*, Elsevier and MIT Press, 1997, Chapter 2, 93–177, [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9); readable copy of the chapter: [CiteSeerX](https://citeseerx.ist.psu.edu/document?doi=05b69c5e97e77e6a07fe91b2b664fd9eccd69c2b&repid=rep1&type=pdf); numbers and pages below are those of the readable copy. Section 3.1: annotated sequents with distinct variables for the assumptions (p. 20) and Definition 3.2 (term assignment for LP: the rules Ax, Cut, P, →L and →R with their terms, and the requirement that the antecedent variables be distinct, p. 21); the remark on cut-free proofs after Definition 3.5 (p. 22).
