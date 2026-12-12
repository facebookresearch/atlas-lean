# Term assignment for the implicational fragments of NL, L and NLP

**Syntactic types and structures.** Fix a set of atomic syntactic types. The implicational syntactic types are generated from them by the two directional implications: if $A$ and $B$ are types, so are $A / B$ and $B \backslash A$. *Structures* are nonempty binary trees of types: every type is a structure, and if $\Gamma$ and $\Delta$ are structures, so is $(\Gamma, \Delta)$. Write $\Gamma[\Delta]$ for a structure $\Gamma$ with a distinguished occurrence of the substructure $\Delta$; in a rule, $\Gamma[\Delta']$ is the result of replacing that occurrence by $\Delta'$.

**Semantic types.** Fix a map $t$ from the atomic syntactic types to the types of [linear lambda terms and constructions](linear-lambda-terms-and-constructions.md), and extend it by

$$t(A / B) = t(B \backslash A) = t(B) \to t(A).$$

**Annotated sequents.** An annotated sequent $\Gamma \Rightarrow u : C$ has a structure $\Gamma$ whose leaves are annotated types $x : A$, with pairwise distinct variables $x$ and each $x$ of semantic type $t(A)$, a syntactic type $C$, and a typed lambda term $u$ of type $t(C)$. Write $u[s/x]$ for the result of substituting $s$ for $x$ in $u$.

**The term assignment for $\mathrm{NL}$** decorates derivations by these rules, in which the antecedent variables of every sequent are pairwise distinct:

- axiom: $x : A \Rightarrow x : A$;
- cut: from $\Delta \Rightarrow u : A$ and $\Gamma[x : A] \Rightarrow s : C$ infer $\Gamma[\Delta] \Rightarrow s[u/x] : C$;
- right rule for $/$: from $(\Gamma, x : B) \Rightarrow s : A$ infer $\Gamma \Rightarrow \lambda x.\,s : A / B$;
- left rule for $/$: from $\Delta \Rightarrow s : B$ and $\Gamma[x : A] \Rightarrow u : C$ infer $\Gamma[(y : A / B, \Delta)] \Rightarrow u[y(s)/x] : C$;
- right rule for $\backslash$: from $(x : B, \Gamma) \Rightarrow s : A$ infer $\Gamma \Rightarrow \lambda x.\,s : B \backslash A$;
- left rule for $\backslash$: from $\Delta \Rightarrow s : B$ and $\Gamma[x : A] \Rightarrow u : C$ infer $\Gamma[(\Delta, y : B \backslash A)] \Rightarrow u[y(s)/x] : C$.

**Structural rules.** $\mathrm{L}$ adds associativity, in both directions: from $\Gamma[((\Delta_1, \Delta_2), \Delta_3)] \Rightarrow u : C$ infer $\Gamma[(\Delta_1, (\Delta_2, \Delta_3))] \Rightarrow u : C$, and conversely. $\mathrm{NLP}$ adds permutation: from $\Gamma[(\Delta_2, \Delta_1)] \Rightarrow u : C$ infer $\Gamma[(\Delta_1, \Delta_2)] \Rightarrow u : C$. Structural rules leave the term unchanged: they move the annotated types with their variables. Adding both structural rules gives $\mathrm{LP}$.

Erasing the variables and terms gives a derivation in the Gentzen calculus of the system, and the decorated derivation computes the term $u$, of type $t(C)$, from the variables of the antecedent.

## Depends on

- [Linear lambda terms and constructions of a sequent](linear-lambda-terms-and-constructions.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Moortgat titles the definition "Term assignment for ‘sublinear’ calculi NL, L, NLP using Λ(LP) as the language of semantic composition" (Section 3.1, Definition 3.8), and writes that "derivations for the various categorial logics are all associated with LP term recipes" and that, "moving on to more discriminating systems, the set of derivable readings further decreases" (Section 3, introduction).

## Sources

- M. Moortgat, "Categorial type logics", in J. van Benthem and A. ter Meulen (eds.), *Handbook of Logic and Language*, Elsevier and MIT Press, 1997, Chapter 2, 93–177, [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9); readable copy of the chapter: [CiteSeerX](https://citeseerx.ist.psu.edu/document?doi=05b69c5e97e77e6a07fe91b2b664fd9eccd69c2b&repid=rep1&type=pdf); numbers and pages below are those of the readable copy. Definition 2.5 (L, NLP and LP add Associativity, Commutativity or both to NL, p. 8); Section 2.2, Definition 2.12 (Gentzen presentation of NL: structures and the $\Gamma[\Delta]$ notation, p. 11) and display (8) (the structural rules P and A, p. 12); Section 3, introduction (pp. 19–20); Section 3.1, display (14) (category-to-type mapping, p. 23) and Definition 3.8 (term assignment for NL, L and NLP, with structural rules neutral for term assignment, p. 23).
