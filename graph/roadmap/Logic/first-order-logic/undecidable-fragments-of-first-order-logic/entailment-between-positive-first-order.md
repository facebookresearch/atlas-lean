# Entailment between positive first-order sentences is undecidable

The input is a pair of finite sentences $\varphi,\psi$ over a common finite relational vocabulary. A positive equality-free formula is built from relation atoms on individual variables using $\wedge$, $\vee$, $\forall$ and $\exists$. Each quantifier binds its variable in its scope. There is no built-in equality, negation, implication, function symbol or individual constant in the input language.

**Theorem.** No algorithm halts on every such pair and correctly decides whether $\varphi\models\psi$: for every structure $M$ on a nonempty domain interpreting the common vocabulary, if $M\models\varphi$ then $M\models\psi$. The models are not restricted to be finite. A countermodel is a *single* structure that satisfies $\varphi$ but not $\psi$. Equivalently, the implication $\varphi\to\psi$ is valid in the surrounding first-order language; the implication is not a constructor of either positive input sentence.

## Proof idea

Start with an equality-free relational sentence $\alpha$ in negation normal form. For each relation symbol $R_i$ occurring in it, introduce a distinct fresh symbol $S_i$ of the same arity. Replace each negated atom $\neg R_i(\bar x)$ by $S_i(\bar x)$, leaving positive atoms unchanged, to obtain $\alpha^+$. Using a tuple of the corresponding arity for each symbol, form the two positive sentences

$$
C=\bigwedge_i\forall\bar x\,(R_i(\bar x)\vee S_i(\bar x)),\qquad
D=\bigvee_i\exists\bar x\,(R_i(\bar x)\wedge S_i(\bar x)).
$$

The output pair is $(\alpha^+\wedge C,D)$ in the **same expanded vocabulary**. A model of $\alpha$ extends to a countermodel by interpreting each $S_i$ as the complement of $R_i$. Conversely, in any countermodel, $C$ gives coverage on every tuple and failure of $D$ gives disjointness on every tuple. Each $S_i$ therefore denotes precisely that complement, and forgetting the fresh symbols gives a model of $\alpha$. Thus $\alpha$ is satisfiable exactly when the output is a no-instance of entailment. A decider for entailment would decide the undecidable source problem by reversing its answer.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), for the decision predicate on finite inputs.

## Proof depends on

- Undecidability of satisfiability for equality-free relational first-order sentences, already witnessed by [the $\forall\exists\forall$ prefix class with one binary relation and monadic relations](../undecidable-prefix-classes/the-prefix-class-forall-exists-forall-is.md).

## Related topics

Positive Horn logic omits disjunction as well as negation. Its decidable entailment problem (Theorem 4.11 in the same paper) is a separate result; here disjunction is permitted in both input sentences.

## Sources

- H. Chen, F. Madelaine and B. Martin, [“Quantified constraints and containment problems”](https://doi.org/10.2168/LMCS-11(3:9)2015), *Logical Methods in Computer Science* 11(3:9), 2015, §2 (language), §4.3, Theorem 4.12 and its proof (the entailment problem and the reduction; the authors credit the proof to Arnaud Durand). See §4.2, Theorem 4.11 for the positive Horn comparison.
