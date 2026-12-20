# When does strict equivalence become propositional identity?

Lewitzka's system $S3_{\equiv}^{\forall}$ adds Lewis S3 modality and quantification over propositions to a language with propositional identity. In a normal model of this system, identity implies strict equivalence. Identifying the two relations in the reverse direction takes additional structure.

**Three tests.** Material equivalence $A\leftrightarrow B$ asks whether truth agrees. Strict equivalence $\Box(A\leftrightarrow B)$ asks whether this agreement is necessary; Lewitzka writes the test as $\Box(A\to B)\land\Box(B\to A)$. Propositional identity $A\equiv B$ instead compares the assigned denotations themselves. The quantifier $\forall x$ ranges over the propositional domain, not just the two truth statuses. The ordinary [modal soundness theorem for S4](../../modal-logic/normal-modal-logics/valid-s4.md) concerns another language and class of models.

**Collapse Theorem (Lewitzka, §5, Theorem 5.2).** Fix a **normal** $S3_{\equiv}^{\forall}$ model (its set $\mathrm{NEC}$ of necessary propositions is nonempty). Define $a\preceq b$ when the denotation of the implication from $a$ to $b$ is in $\mathrm{NEC}$. The following are equivalent:

1. The model's classical algebraic reduct is a Boolean algebra **and** the Collapse Axiom holds: $(\Box A\land\Box B)\to(A\equiv B)$ for all $A,B$.
2. The same reduct is a Boolean algebra **and** $\mathrm{NEC}=\{f_\top\}$: the denotation of $\top$ is the only necessary proposition.
3. The preorder $\preceq$ is a partial order: $a\preceq b$ and $b\preceq a$ imply $a=b$.
4. Strict equivalence coincides with propositional identity: for every assignment of denotations to $x,y$, $x\equiv y$ is true exactly when $\Box(x\to y)\land\Box(y\to x)$ is true.

**Why both conditions?** By Lemma 5.1, identity always gives the two necessary implications. Conversely, strict equivalence gives $a\preceq b$ and $b\preceq a$. To infer $a=b$ one needs antisymmetry. In general the algebra is only a Boolean *prelattice*: taking the quotient by mutual preorder gives a Boolean algebra, but different elements may have the same image. A Boolean algebra alone need not have just one necessary proposition; the Collapse Axiom alone need not give antisymmetry. These are facts about Lewitzka's normal modal models, not axioms or decision results for base SCI, whose language has no $\Box$.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Modal formulas and the box connective](../../modal-logic/kripke-semantics/formula.md)
- [Boolean algebra](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md)

## Proof depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Boolean algebra](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md)

## Sources

- Steffen Lewitzka, [*Denotational Semantics for Modal Systems S3–S5 Extended by Axioms for Propositional Quantifiers and Identity*](https://doi.org/10.1007/s11225-014-9577-9), *Studia Logica* 103 (2015), 507–544. Numbering of [arXiv:1212.6576v5](https://arxiv.org/abs/1212.6576): §2 (system), §3, Definitions 3.1, 3.4 and 3.8 (algebra, normal models and satisfaction), §5, Lemma 5.1 and Theorem 5.2 including the remarks immediately following it.
