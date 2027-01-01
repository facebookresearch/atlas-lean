# Formula classes for induction and comprehension

In $L_2$, a formula is *arithmetical* when it has no set quantifier. It is *bounded*
when its only quantifiers are bounded number quantifiers. For a term $t$ in which $m$
does not occur, these have the forms

$$
\begin{aligned}
\forall m<t\,\theta &\quad\text{meaning}\quad \forall m\,(m<t\to\theta),\\
\exists m<t\,\theta &\quad\text{meaning}\quad \exists m\,(m<t\land\theta).
\end{aligned}
$$

A bound $m\le t$ here stands for $m<t+1$. With a bounded matrix $\theta$,
$\exists m\,\theta$ is the defining form of a $\Sigma^0_1$ formula and $\forall m\,\theta$
that of a $\Pi^0_1$ formula. With an arithmetical matrix $\psi$, the defining form of a
$\Pi^1_1$ formula is $\forall Y\,\psi$ with $Y$ a set variable. These are syntactic forms;
free number and set parameters are allowed throughout.

## Depends on

- [The two sorts of second-order arithmetic](language.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definitions I.3.1,
  I.5.1 and I.7.1, including the bounded quantifiers on p. 24.
