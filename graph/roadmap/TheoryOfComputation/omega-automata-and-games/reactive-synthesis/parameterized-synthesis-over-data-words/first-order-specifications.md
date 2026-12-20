# First-order logic on processes and event positions

For an [execution](process-executions.md) $w$, variables range over the processes of the
population and the positions of $w$. Write $D$ for this domain. Under an assignment of
domain elements to variables, the atoms have these meanings:

- Equality is identity. For $\theta\in\{\mathrm{s},\mathrm{e},\mathrm{se}\}$, $\theta(x)$
  means that $x$ is a process in $P_\theta$. For an action $a$, $a(x)$ means that $x$ is a
  position whose event has action $a$.
- The same-process relation $x\sim y$ is the equivalence relation that groups each process
  with the positions carrying that process.
- Both $x<y$ and $+1(x,y)$ require positions. The former means that $x$ precedes $y$ and
  the latter that $y$ is the immediate successor of $x$.

Boolean connectives have their usual truth tables. When $D$ is nonempty, let
$\beta[x\mapsto d]$ assign $d\in D$ to $x$ and agree with the assignment $\beta$ on
all other variables. For a formula $\psi$:

- $\exists x\,\psi$ holds under $\beta$ if and only if $\psi$ holds under
  $\beta[x\mapsto d]$ for some $d\in D$.
- $\forall x\,\psi$ holds under $\beta$ if and only if $\psi$ holds under
  $\beta[x\mapsto d]$ for every $d\in D$.

A sentence has no free variables. For $R\subseteq\{\sim, <, +1\}$, the logic
$\mathrm{FO}[R]$ allows equality, the type and action predicates, and just the additional
relations in $R$. In $\mathrm{FO}^2[R]$ at most two variable names may occur, with reuse
under quantifiers.

## Depends on

- [Processes, events and executions](process-executions.md)

## Proof depends on

None.

## Expansion

Separate the syntax of the two fragments from satisfaction on an execution. How does the
semantics treat an execution with neither processes nor positions? In particular, is an
empty domain admitted, and if so, how are quantified sentences evaluated there? Check the
convention for processes that occur at no position as well.

## Sources

- ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
  (`915ba62653a1`, Logic), citing B. Bérard, B. Bollig, M. Lehaut and N. Sznajder,
  *Parameterized synthesis for fragments of first-order logic over data words*, FoSSaCS 2020,
  pp. 97–118, [arXiv:1910.14294v1](https://arxiv.org/abs/1910.14294v1), §§2–3 (not read; unverified).
