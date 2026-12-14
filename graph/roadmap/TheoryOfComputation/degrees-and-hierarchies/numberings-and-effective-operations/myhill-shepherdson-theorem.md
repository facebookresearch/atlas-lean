# Myhill–Shepherdson theorem

Every effective operation on the partial computable functions is monotone and continuous, being induced by an enumeration operator on finite approximations.

**Theorem (Myhill and Shepherdson, 1955).** Let $(\varphi_e)$ be an acceptable numbering. A map $F$ from partial computable functions to partial computable functions is an *effective operation* if there is a total computable $h$ with $F(\varphi_e) = \varphi_{h(e)}$ for every $e$. For every effective operation $F$: (i) $F$ is monotone: $\alpha \subseteq \beta$ (as graphs) implies $F(\alpha) \subseteq F(\beta)$; and (ii) $F$ is continuous: for every partial computable $\alpha$ and all $n, m$, $F(\alpha)(n) = m$ holds if and only if $F(\theta)(n) = m$ for some finite function $\theta \subseteq \alpha$. Conversely, every monotone continuous operation whose restriction to finite functions is effectively enumerable (uniformly in canonical indices) is an effective operation.

## Expansion

Monotonicity and continuity are proved by contradiction using the recursion theorem: if $F(\alpha)(n) = m$ but no finite subfunction yields $m$, construct by the recursion theorem an index $e$ whose function copies $\alpha$ until the computation of $\varphi_{h(e)}(n)$ converges, and then stops, obtaining a finite function on which $F$ gives $m$, a contradiction; similarly for monotonicity. The converse composes the enumeration of finite approximations with the s-m-n theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Kleene's recursion theorem and the s-m-n theorem
- Canonical indices of finite functions
- Enumeration operators on graphs of partial functions

## Depends on

- [Rogers's fixed-point theorem for acceptable numberings](../../computability/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [A quine](../../computability/kleene-s-recursion-theorem/exists-quine.md)
- [Recursive functions are the Turing-computable functions](../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/turing-recursive-equiv.md)

## Proof depends on

- [Rogers's fixed-point theorem for acceptable numberings](../../computability/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [A quine](../../computability/kleene-s-recursion-theorem/exists-quine.md)
- [Recursive functions are the Turing-computable functions](../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/turing-recursive-equiv.md)

## Sources

- J. Myhill and J. C. Shepherdson, "Effective operations on partial recursive functions", *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 1 (1955), 310–317, [https://doi.org/10.1002/malq.19550010407](https://doi.org/10.1002/malq.19550010407) (main theorem).
