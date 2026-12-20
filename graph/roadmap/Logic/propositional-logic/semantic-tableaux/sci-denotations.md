# Formulas, denotations and truth in SCI

A truth table answers whether a sentence is true. Suszko's Sentential Calculus with Identity (SCI) also lets a sentence ask whether two sentences denote the very same proposition. Its output is still a proposition, not a comparison of strings.

**Language.** Start with countably many atoms. From formulas $A,B$ form $\neg A$, $A\to B$ and $A\equiv B$. Only these three connectives are primitive here. Fix the abbreviations $A\land B:=\neg(A\to\neg B)$ and $A\leftrightarrow B:=(A\to B)\land(B\to A)$. The latter is the material biconditional. Fixing the expansion matters inside an identity: another classically equivalent spelling need not have the same denotation.

**Model.** Take a nonempty set $U$, a designated subset $D\subseteq U$ and total functions $n:U\to U$, $i,e:U^2\to U$. For **every** $x,y\in U$ require

$$
 n(x)\in D\iff x\notin D,\qquad i(x,y)\in D\iff(x\notin D\text{ or }y\in D),\qquad e(x,y)\in D\iff x=y.
$$

Think of a [logical matrix](../intuitionistic-many-valued-and-substructural-logics/recognizing-problems-for-propositional-calculi/non-deterministic-logical-matrices.md) with single-valued operations. $D$ and its complement must both be inhabited: $x$ and $n(x)$ have opposite statuses. The clauses prescribe the *status* of an output, not which member of that status class it is.

**Four levels.** $A$ is a formula (a syntax tree). An assignment $v$ sends atoms into $U$; extend it recursively, interpreting $\neg,\to,\equiv$ by $n,i,e$. Then $v(A)\in U$ is its denotation. Satisfaction $M,v\models A$ means $v(A)\in D$. Validity $\models A$ means satisfaction for **every** assignment in **every** SCI model. In contrast, one model and one assignment suffice for satisfiability.

There are exactly two answers to the satisfaction question, not necessarily two members of $U$. Even different atoms can receive the same value. Conversely, agreeing in truth under all interpretations need not make two formulas co-denote in each interpretation. Neither syntactic equality, proof objects, nor propositions identified up to logical equivalence can serve as the general denotations here. An ordinary Boolean algebra captures classical operations; by itself it supplies neither a chosen designation nor SCI's proposition-valued identity operation.

## Depends on

- [Logical matrices and designated values](../intuitionistic-many-valued-and-substructural-logics/recognizing-problems-for-propositional-calculi/non-deterministic-logical-matrices.md)

## Proof depends on

None.

## Sources

- Golińska-Pilarek, Huuskonen and Zawidzki, [*Tableau-based Decision Procedure for Non-Fregean Logic of Sentential Identity*](https://doi.org/10.1007/978-3-030-79876-5_3), CADE-28 (2021); [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697), §2, syntax, clauses (1)–(3), and the distinction between abbreviations and independent connectives after Example 1.
- Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2 (2019), formulas, models, satisfaction and validity.
