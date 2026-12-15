# Martin's domination characterization of high degrees

A set has high Turing degree, meaning its jump computes the double jump of the empty set, exactly when it computes a function eventually dominating every computable function.

**Theorem (Martin, 1966).** For a set $A \subseteq \mathbb{N}$ let $A'$ denote its Turing jump and $\emptyset''$ the jump of the halting set. A function $f : \mathbb{N} \to \mathbb{N}$ *dominates* $g$ if $f(n) \ge g(n)$ for all but finitely many $n$. Then $\emptyset'' \le_T A'$ if and only if there is a total $f \le_T A$ that dominates every total computable function.

## Expansion

Write $\varphi_{e,s}(n)\downarrow$ when the $e$-th partial computable function converges on input $n$ within $s$ steps; this is a computable relation of $(e, s, n)$. The set $\mathrm{Tot} = \{e : \varphi_e \text{ total}\}$ is $\Pi^0_2$-complete, so $\emptyset'' \equiv_T \mathrm{Tot}$.

($\Leftarrow$) Let $f \le_T A$ dominate every total computable function. If $\varphi_e$ is total, its running-time function $t_e(n) = \min\{s : \varphi_{e,s}(n)\downarrow\}$ is total computable, so $t_e(n) \le f(n)$ for almost all $n$. Hence

$$
e \in \mathrm{Tot} \iff \exists c \,\bigl[\, \forall n \lt c \;\, \varphi_e(n)\downarrow \;\wedge\; \forall n \ge c \;\, \varphi_{e, f(n)}(n)\downarrow \,\bigr].
$$

The right side implies totality, and the converse holds with $c$ beyond the finitely many exceptions to $t_e \le f$. For fixed $(e, c)$ the bracket is the conjunction of a $\Sigma^0_1$ statement and a $\Pi^0_1(A)$ statement (since $f \le_T A$), so it is decidable from $A'$, using $\emptyset' \le_T A'$. Thus $\mathrm{Tot}$ is c.e. in $A'$. Its complement is $\Sigma^0_2$, hence c.e. in $\emptyset'$ and so c.e. in $A'$. A set that is c.e. in $A'$ together with its complement is computable from $A'$, so $\emptyset'' \le_T \mathrm{Tot} \le_T A'$.

($\Rightarrow$) Suppose $\emptyset'' \le_T A'$, so $\mathrm{Tot} \le_T A'$. The limit lemma relativized to $A$ gives an $A$-computable $g(e, s) \in \{0, 1\}$ with $\lim_s g(e, s) = \chi_{\mathrm{Tot}}(e)$ for every $e$. Define $f(n)$ as follows: search for the least stage $s \ge n$ such that $\varphi_{e,s}(n)\downarrow$ for every $e \le n$ with $g(e, s) = 1$, and put $f(n) = \max\bigl(\{s\} \cup \{\varphi_e(n) : e \le n,\ g(e, s) = 1\}\bigr)$. The search terminates for every $n$: for the finitely many $e \le n$, $g(e, s)$ equals $\chi_{\mathrm{Tot}}(e)$ for all large $s$, and then the indices with $g(e,s) = 1$ are exactly the total ones among $e \le n$, which all converge on $n$ within some number of steps; a false guess $g(e,s) = 1$ at a small stage cannot block the search forever, because the search moves on to larger $s$. Hence $f \le_T A$ is total. If $\varphi_e$ is total, let $s_e$ be such that $g(e, s) = 1$ for all $s \ge s_e$. For $n \ge \max(e, s_e)$ the stage $s$ chosen for $n$ satisfies $s \ge n \ge s_e$, so $g(e, s) = 1$, $e \le n$, and therefore $f(n) \ge \varphi_e(n)$. Thus $f$ dominates every total computable function.

Key unstated prerequisites needed before this node is ready for formalization:

- The Turing jump, the double jump $\emptyset''$, and monotonicity $\emptyset \le_T A \Rightarrow \emptyset' \le_T A'$
- $\Pi^0_2$-completeness of the index set $\mathrm{Tot}$ of total functions, and computability of the step-counting relation $\varphi_{e,s}(n)\downarrow$
- Relativized complementation theorem: a set is computable from $B$ if and only if it and its complement are c.e. in $B$
- The Shoenfield limit lemma relativized to an oracle $A$: $X \le_T A'$ if and only if $\chi_X$ is the pointwise limit of an $A$-computable $\{0,1\}$-valued function

## Depends on

- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Post's theorem: $\Delta_{n+1}$ sets and the jump](../post-jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Proof depends on

- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Post's theorem: $\Delta_{n+1}$ sets and the jump](../post-jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Shoenfield limit lemma](../structure-of-the-turing-degrees/shoenfield-limit-lemma.md)

## Sources

- D. A. Martin, "Classes of recursively enumerable sets and degrees of unsolvability", *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 12 (1966), 295–310, [https://doi.org/10.1002/malq.19660120125](https://doi.org/10.1002/malq.19660120125) (dominant functions and high degrees).
