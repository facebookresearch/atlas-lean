# Equational consequence and E-algebras

Let $\Sigma$ be a first-order signature, $V$ a set of variables and $T_\Sigma(V)$ the set of terms over $V$ (see [Terms of a first-order language](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)). Let $E$ be any set of pairs $(s,t)$ of such terms, each read as the equation $s \approx t$ universally quantified over its variables. Both $V$ and $E$ may be empty. With the countably infinite variable set of the source, there are always terms; here $T_\Sigma(V)$ can be empty if there are neither variables nor constants.

Fix a universe $\mathcal U$ of possible carriers. For a $\Sigma$-structure $\mathcal A$ with carrier $A \in \mathcal U$ and an assignment $\beta : V \to A$, write $s^{\mathcal A}[\beta]$ for the value of $s$ (see [Evaluation of terms in a structure](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)). Then:

- $\mathcal A$ is an *$E$-algebra* exactly when $A$ is nonempty and $s^{\mathcal A}[\beta] = t^{\mathcal A}[\beta]$ for every $(s,t) \in E$ and every assignment $\beta : V \to A$.
- For $s,t \in T_\Sigma(V)$, *equational consequence* $s \approx_E t$ holds exactly when $s^{\mathcal A}[\beta] = t^{\mathcal A}[\beta]$ for every $E$-algebra $\mathcal A$ with carrier in $\mathcal U$ and every assignment $\beta : V \to A$. This relation is the *equational theory* of $E$ with $\mathcal U$ as a parameter.

The universe $\mathcal U$ is a free parameter. The source quantifies over all $E$-algebras instead. By convention, an application that compares $\approx_E$ with truth in the quotient term algebra $T_\Sigma(V)/E$ takes $\mathcal U$ large enough to contain a copy of that algebra; for a countably infinite set of variables, see [Birkhoff's completeness theorem for equational logic](birkhoff-s-completeness-theorem.md).

The *rewrite relation* $\to_E$ is the least relation on $T_\Sigma(V)$ with the following two properties:

- $l\sigma \to_E r\sigma$ for every $(l,r) \in E$ and every map $\sigma : V \to T_\Sigma(V)$. For a term $u$, the notation $u\sigma$ means simultaneous substitution of $\sigma(x)$ for each variable $x$ in $u$.
- For every $n$-ary function symbol $f$ and $1 \le i \le n$, a step $s \to_E t$ gives a step from $f$ applied to any tuple of terms with $s$ in slot $i$ to the same application with $t$ in that slot. There is no such slot for $n=0$.

The symmetric closure of $\to_E$ relates $s$ and $t$, written $s \leftrightarrow_E t$, exactly when $s \to_E t$ or $t \to_E s$. Write $\to_E^*$ and $\leftrightarrow_E^*$ for the reflexive transitive closures of $\to_E$ and $\leftrightarrow_E$, respectively. The latter closure is called *conversion*. These closures are defined even on the empty term set; when the term set is nonempty, see [Abstract reduction system](../term-rewriting/abstract-reduction-system.md).

- $E$ is *terminating* exactly when the converse of $\to_E$ is well founded.
- $E$ is *confluent* exactly when, for any terms $a,b,c$ with $a \to_E^* b$ and $a \to_E^* c$, there is a term $d$ with $b \to_E^* d$ and $c \to_E^* d$.
- $E$ is *convergent* exactly when it is both confluent and terminating.

## Remarks

The source's claims beyond the statement above. The source defines $\to_E$ by positions (§4.2, p. 106): $s \to_E t$ when, for some $(l,r) \in E$, substitution $\sigma$ and position $p$ of $s$, the subterm of $s$ at $p$ is $l\sigma$ and $t$ is $s$ with that subterm replaced by $r\sigma$, with no restrictions on $l$ and $r$ (compare [Term rewriting systems](../automated-deduction/term-rewriting-systems.md)).

## Sources

- U. Waldmann, [*Automated Reasoning I*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), Max Planck Institute for Informatics, winter term 2019/20, §3.1, pp. 44–49 (signature, terms, positions and substitutions), §3.2, pp. 50–51 (nonempty carriers, assignments and evaluation), §4.2, pp. 106–107 and 109 (rewriting, $E$-algebras, consequence and equational theory), §1.2, pp. 3–4 and §4.3, p. 110 (closures, termination, confluence and convergence). The notes use countably many variables, substitutions fixing all but finitely many variables and all $E$-algebras. The arbitrary variable set, unrestricted substitution maps and fixed carrier universe are conventions of the linked statement.
