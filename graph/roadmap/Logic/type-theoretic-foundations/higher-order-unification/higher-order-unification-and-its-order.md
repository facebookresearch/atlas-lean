# Higher-order unification and its order

Higher-order unification asks whether two terms of the simply typed λ-calculus with free variables become convertible after substituting terms for the variables. Its $n$-th-order version requires the two terms and every substituted term to be of order $n$: each variable occurring in them, bound or free, has a type of order at most $n$, and each constant a type of order at most $n + 1$.

**Types and order.** [Simple types](../../../ComputerScience/type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md) are built from base types $\alpha$ by $A \to B$. The *order* of a type is $\operatorname{ord} \alpha = 1$ and $\operatorname{ord}(A \to B) = \max(\operatorname{ord} A + 1, \operatorname{ord} B)$. A term is *of order $n$* if all variables occurring in it, bound ones included, have types of order at most $n$ and all its constants have types of order at most $n + 1$.

**Problem.** An instance of *higher-order unification* is a typing context $\Gamma$ of free variables and two terms $s, t$ of the same type $A$ in the simply typed λ-calculus with constants. It is solvable if there are a context $\Delta$ and a substitution $\sigma$, assigning to each variable of $\Gamma$ a term of the same type in context $\Delta$, such that $s[\sigma]$ and $t[\sigma]$ are $\beta$-convertible (convertibility is the equivalence closure of $\beta$-reduction; $\eta$ is not included):

$$
s[\sigma] \equiv_\beta t[\sigma].
$$

For $n \geq 1$, an instance of *$n$-th-order unification* is a context $\Gamma$ and two terms $s, t$ that have the same type $A$ in $\Gamma$ and are of order $n$. It is solvable if there are a context $\Delta$ and a substitution $\sigma$ that assigns to each variable $x : B$ of $\Gamma$ a term of type $B$ in $\Delta$ that is of order $n$, such that $s[\sigma] \equiv_\beta t[\sigma]$. The case $n = 0$ is excluded: there an instance such as $x : \beta \vdash a \overset{?}{=} a : \alpha$ fails to be unifiable merely because the base type $\beta$ has no closed term. First-order unification is the usual syntactic unification of first-order terms. Second-order unification is often stated for first-order terms over a signature extended with function variables, which stand for λ-abstractions over first-order terms. That presentation uses a single base type and function symbols of order at most two, whereas a term of order two in the sense above may also contain constants of order three.

## Depends on

- [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)
- [Simple types](../../../ComputerScience/type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md)

## Proof depends on

None.

## Expansion

The context $\Delta$ lets a unifier introduce fresh variables. For $f : \alpha \to \alpha$, the terms $\lambda x y.\, f\, x$ and $\lambda x y.\, f\, y$ are unified by $f \mapsto \lambda \_.\, z$ in the context $z : \alpha$; if only closed terms could be substituted, these terms would be unifiable exactly when $\alpha$ has a closed term.

First-order unification is decidable (Robinson 1965) and even has linear-time decision procedures (Martelli and Montanari 1976; Paterson and Wegman 1978), as Spies and Forster recall. Restricting the order of the substitution as well as of the terms does not change solvability: a unifier of two order-$n$ terms can be turned into one of order $n$. The source therefore reduces $n$-th-order unification to general higher-order unification.

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 143–157, doi:[10.1145/3372885.3373832](https://doi.org/10.1145/3372885.3373832), read in the authors' open-access copy at <https://www.ps.uni-saarland.de/Publications/documents/SpiesForster_2019_UndecidabilityHOU.pdf>: Section 1 (history, first-order unification), Section 2 ($\beta$-convertibility, Definition 2.6 and the remark after it on fresh variables) and Section 3 (order typing, Definition 3.3 of $n$-th-order unification with the remark after it restricting to $n \geq 1$, and the reduction to general unification in Section 3.1).
- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>: Section 2 (a single base type, function symbols of order at most two, terms in normal form without λ below the top).
