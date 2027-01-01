# Decidability, complexity and finite model property of the guarded fragment

The guarded fragment of first-order logic has decidable satisfiability and the finite model property; its satisfiability problem is 2EXPTIME-complete, and EXPTIME-complete for sentences over vocabularies of any fixed arity bound at least two.

**Theorem (Andréka, van Benthem and Németi, 1998; Grädel, 1999).** Let $\mathrm{GF}$ be the guarded fragment of first-order logic, with signature, formula grammar and guard condition exactly as on the base page on the guarded fragment: relational signatures with equality, and quantification only in the forms $\exists \bar y\, (\alpha \wedge \psi)$ and $\forall \bar y\, (\alpha \rightarrow \psi)$ where the guard $\alpha$ is an atom containing every quantified variable $\bar y$ and every free variable of $\psi$. Then: (i) satisfiability of $\mathrm{GF}$ sentences is decidable (Andréka, van Benthem and Németi); (ii) every satisfiable $\mathrm{GF}$ sentence has a finite model (Grädel); (iii) satisfiability of $\mathrm{GF}$ sentences, with the vocabulary part of the input, is $\mathrm{2EXPTIME}$-complete (Grädel); (iv) for every fixed $r \ge 2$, satisfiability of $\mathrm{GF}$ sentences over vocabularies all of whose relation symbols have arity at most $r$ (with arbitrarily many such symbols in the input) is $\mathrm{EXPTIME}$-complete, the lower bound holding already for $r = 2$ (Grädel).

## Expansion

Guarded formulas are invariant under guarded bisimulation, so a satisfiable sentence has a tree-like model obtained by guarded unravelling. Grädel translates guarded sentences into alternating tree automata running on the unravellings, which gives the doubly exponential upper bound, and singly exponential when the arity, hence the size of guarded sets, is bounded. The lower bounds encode alternating Turing machines with exponential, respectively polynomial, space, using relations of unbounded arity for the doubly exponential bound and binary relations for $\mathrm{EXPTIME}$-hardness. The finite model property is obtained by constructing finite models from finitely many guarded types with a Herwig-type extension of partial isomorphisms.

Key unstated prerequisites needed before this node is ready for formalization:

- Guarded bisimulation and guarded unravelling
- Alternating tree automata and the complexity of their emptiness problem
- Herwig's extension theorem for partial isomorphisms

## Depends on

- [Guarded fragment of first-order logic](../../undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)

## Proof depends on

- [Guarded fragment of first-order logic](../../undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)

## Sources

- H. Andréka, J. van Benthem and I. Németi, "Modal languages and bounded fragments of predicate logic", Journal of Philosophical Logic 27(3) (1998), 217–274, [doi:10.1023/A:1004275029985](https://doi.org/10.1023/A:1004275029985) (decidability of the guarded fragment).
- E. Grädel, "On the restraining power of guards", Journal of Symbolic Logic 64(4) (1999), 1719–1742, [doi:10.2307/2586808](https://doi.org/10.2307/2586808) (complexity bounds, the bounded-arity case and the finite model property).
