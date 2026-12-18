# Bradley–Manna–Sipma decidable array property fragment

Satisfiability is decidable for the array property fragment, whose formulas universally quantify array indices under Presburger guards, provided the quantifier-free combination of the underlying theories is decidable, because universal index quantifiers can be instantiated over a finite index set.

**Theorem (Bradley, Manna and Sipma, 2006).** Work in the theory of arrays with integer indices and elements from theories $T_1, \dots, T_r$, and assume, as in Theorem 1 of Bradley, Manna and Sipma, that satisfiability of quantifier-free formulas in the combination of the theory of equality with uninterpreted functions, Presburger arithmetic and $T_1, \dots, T_r$ is decidable. Following their Definitions 4–5, an *index guard* is built by $\wedge$ and $\vee$ from atoms $e_1 \le e_2$ and $e_1 = e_2$, where each $e_j$ is either a universally quantified index variable or a Presburger term over constants and free (existentially quantified) integer variables that does not contain universally quantified variables; an *array property* is a formula $\forall \bar i\, (\varphi_I(\bar i) \rightarrow \varphi_V(\bar i))$ in which $\varphi_I$ is an index guard and the universally quantified indices occur in the value constraint $\varphi_V$ only as array reads $a[i]$, never nested inside another read. The array property fragment consists of the existential closures of Boolean combinations of quantifier-free literals and array properties in which, in negation normal form, array properties occur only positively. Satisfiability of formulas of the array property fragment is decidable.

## Expansion

The decision procedure replaces array writes by fresh arrays constrained by read-over-write axioms and collects the finite index set $\mathcal I$ of terms that occur as read indices $a[t]$ outside the scope of quantifiers or as Presburger terms in index guards; if $\mathcal I$ is empty, a single fresh index constant is added, since otherwise a formula such as $\forall i\, (a[i] \ne a[i])$ would be instantiated by nothing and wrongly accepted. Every array property is replaced by the conjunction of its instances over all tuples from $\mathcal I$, which yields a quantifier-free formula of the combined theory. The key lemma shows that a model of the instantiated formula extends to a model of the original by interpreting each array as constant on the intervals between consecutive values of the index set, which index guards of the restricted form and unnested reads cannot distinguish.

Key unstated prerequisites needed before this node is ready for formalization:

- Read-over-write elimination of array writes
- Index sets for instantiation and the fallback fresh index
- Decidability of the quantifier-free combination of equality with uninterpreted functions, Presburger arithmetic and the element theories

## Depends on

- [Read-over-write reduction for the theory of arrays](../satisfiability-modulo-theories/read-over-write-reduction-for-the-theory-of.md)

## Proof depends on

- [Read-over-write reduction for the theory of arrays](../satisfiability-modulo-theories/read-over-write-reduction-for-the-theory-of.md)
- [Nelson–Oppen combination of decision procedures](../satisfiability-modulo-theories/nelsonoppen-combination-of-decision-procedures.md)

## Sources

- A. R. Bradley, Z. Manna and H. B. Sipma, "What's decidable about arrays?", in *Verification, Model Checking, and Abstract Interpretation (VMCAI 2006)*, Lecture Notes in Computer Science 3855, Springer (2006), 427–442, [doi:10.1007/11609773_28](https://doi.org/10.1007/11609773_28) (Definitions 4–5 and Theorem 1).
