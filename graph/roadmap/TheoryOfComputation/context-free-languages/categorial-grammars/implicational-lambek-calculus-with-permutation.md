# Derivability in the implicational Lambek calculus with permutation

Fix a set of atomic types. The *implicational types* are generated from the atomic types by the binary connective $\to$: every atomic type is a type, and if $A$ and $B$ are types, so is $A \to B$. A *sequent* $\Gamma \Rightarrow B$ consists of a nonempty finite sequence $\Gamma = A_1, \dots, A_n$ of types, its antecedent, and a type $B$, its succedent.

Derivability in the implicational fragment of $\mathrm{LP}$, the Lambek calculus with permutation, is the least set of sequents closed under the following rules, where $A, B, C$ are types and $\Gamma, \Delta$ are finite sequences of types, possibly empty, subject to every sequent in a rule having a nonempty antecedent:

- axiom: $A \Rightarrow A$;
- cut: from $\Gamma \Rightarrow A$ and $A, \Delta \Rightarrow B$ infer $\Gamma, \Delta \Rightarrow B$;
- permutation: from $\Gamma, A, B, \Delta \Rightarrow C$ infer $\Gamma, B, A, \Delta \Rightarrow C$;
- left implication: from $\Delta \Rightarrow A$ and $\Gamma, B \Rightarrow C$ infer $\Gamma, \Delta, A \to B \Rightarrow C$;
- right implication: from $\Gamma, A \Rightarrow B$ infer $\Gamma \Rightarrow A \to B$.

The nonemptiness condition means that right implication applies only when $\Gamma$ is nonempty, and that left implication needs $\Delta$ nonempty. With permutation, the antecedent may be read as a multiset; the two directional implications of the Lambek calculus collapse into the single implication $\to$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Moortgat, "Categorial type logics", in J. van Benthem and A. ter Meulen (eds.), *Handbook of Logic and Language*, Elsevier and MIT Press, 1997, Chapter 2, 93–177, [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9); readable copy of the chapter: [CiteSeerX](https://citeseerx.ist.psu.edu/document?doi=05b69c5e97e77e6a07fe91b2b664fd9eccd69c2b&repid=rep1&type=pdf); numbers and pages below are those of the readable copy. Section 2.1, the paragraph before Definition 2.5 (adding associative and commutative resource management to NL gives LP, p. 7); Definition 2.13 (sugared Gentzen presentation: antecedents are nonempty sequences, interpreted as multisets for LP, and the context variables can be empty, pp. 12–13); Section 3.1 (the LP type language, in which the two implications collapse in the presence of Permutation, p. 20) and Definition 3.2 (the rules Ax, Cut, P, →L and →R, p. 21).
