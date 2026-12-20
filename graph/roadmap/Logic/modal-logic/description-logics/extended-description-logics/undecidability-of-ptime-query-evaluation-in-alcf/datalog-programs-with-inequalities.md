# Datalog programs with inequalities over ABoxes

A *Datalog rule* $\rho$ has the form $S(\vec x) \leftarrow R_1(\vec y_1) \wedge \dots \wedge R_n(\vec y_n)$ with $n > 0$, where $S, R_1, \dots, R_n$ are relation symbols (concept names as unary and role names as binary symbols, and further symbols of any arity) and $\vec x, \vec y_1, \dots, \vec y_n$ are tuples of variables of their arities; $S(\vec x)$ is the *head* of $\rho$, $R_1(\vec y_1) \wedge \dots \wedge R_n(\vec y_n)$ is its *body*, and every variable of the head occurs in the body (the rule is [safe](../../../../../ComputerScience/databases/datalog/safe.md)). A *Datalog program* $\Pi$ consists of finitely many Datalog rules and a designated *goal relation* $\mathsf{goal}$ that occurs in no rule body, as for the [rules](../../../../../ComputerScience/databases/datalog/rule.md) and [programs](../../../../../ComputerScience/databases/datalog/program.md) of [Datalog](../../../../../ComputerScience/databases/datalog/datalog-programs-and-the-immediate-consequence-operator.md) over a database. The relation symbols occurring in some rule head are the *intensional* relation symbols (IDBs) of $\Pi$, and the others its *extensional* relation symbols (EDBs), as for [IDB relations](../../../../../ComputerScience/databases/datalog/is-idb.md) of Datalog programs; $\mathsf{goal}$ is an IDB. The *arity* of $\Pi$ is that of $\mathsf{goal}$; $\Pi$ is *Boolean* if its arity is $0$, and *monadic* if every IDB other than $\mathsf{goal}$ is unary. A *$\mathrm{Datalog}^{\neq}$ program* may also use atoms $y \neq y'$ between variables in its rule bodies, and is monadic under the same condition.

For an [ABox](aboxes-under-the-standard-name-assumption.md) $\mathcal A$ and a tuple $\vec a$ of individual names in $\mathsf{Ind}(\mathcal A)$ of the arity of a $\mathrm{Datalog}^{\neq}$ program $\Pi$, $\Pi$ *returns* $\vec a$ on $\mathcal A$, written $\mathcal A \models \Pi(\vec a)$, if $\mathsf{goal}(\vec a)$ belongs to the least set $F$ of facts over $\mathsf{Ind}(\mathcal A)$ that contains $\mathcal A$ and, for every rule of $\Pi$ with head $S(\vec x)$ and every map $h$ from the variables of the rule to $\mathsf{Ind}(\mathcal A)$ that sends each relational atom $R(\vec y)$ of its body to a fact $R(h(\vec y)) \in F$ and the two variables of each atom $y \neq y'$ of its body to distinct individual names, contains $S(h(\vec x))$: the [minimum model](../../../../../ComputerScience/databases/datalog/min-model.md) of $\Pi$ containing $\mathcal A$, as for Datalog programs, with the atoms $y \neq y'$ holding between distinct individual names.

## Remarks

The source's claims beyond the statement above. The source finds inequalities in rule bodies more natural than pure Datalog programs for description logics with functional roles, such as $\mathcal{ALCFI}$ (p. 9). The page lets the relation symbols include, besides the concept and role names, symbols of any arity, and takes the minimum-model semantics of Datalog programs, with inequality atoms holding between distinct individual names; for the answers of a program on an ABox the source refers to S. Ceri, G. Gottlob and L. Tanca, *What you always wanted to know about datalog (and never dared to ask)*, *IEEE Transactions on Knowledge and Data Engineering* 1(1), pp. 146–166, 1989, its reference [CGT89], which was not read.

## Depends on

- [Datalog programs and the immediate consequence operator](../../../../../ComputerScience/databases/datalog/datalog-programs-and-the-immediate-consequence-operator.md)
- [Rule](../../../../../ComputerScience/databases/datalog/rule.md)
- [Program](../../../../../ComputerScience/databases/datalog/program.md)
- [Is IDB](../../../../../ComputerScience/databases/datalog/is-idb.md)
- [Safe](../../../../../ComputerScience/databases/datalog/safe.md)
- [Min Model](../../../../../ComputerScience/databases/datalog/min-model.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 2, pp. 8–9 (Datalog rules and programs, monadic programs, answers on an ABox, and $\mathrm{Datalog}^{\neq}$ programs).
