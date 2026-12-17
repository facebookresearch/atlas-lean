# Finite bottom-up tree automata

A finite bottom-up tree automaton is a tuple $A=(Q,\Sigma,R,F)$. Here $\Sigma$ is a signature of symbols with fixed nonnegative arities, $Q$ is a finite set of state constants disjoint from $\Sigma$, and $F\subseteq Q$ is the set of final states. The finite set $R$ consists of rules $f(q_1,\ldots,q_n)\to q$, where $f\in\Sigma$ has arity $n$ and $q,q_1,\ldots,q_n\in Q$; for $n=0$ the left side is the constant $f$. Write $T_\Gamma$ for the finite variable-free terms over a signature $\Gamma$. For $q\in Q$, set $T(A,q)=\{v\in T_\Sigma:v\to_R^*q\}$, where $\to_R^*$ allows zero or more replacements of a subterm matching a rule's left side by its right side. The language recognized by $A$ is $T(A)=\bigcup_{q\in F}T(A,q)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard, and M. Veanes, “Rigid Reachability,” ASIAN (1998), [authors’ proceedings copy](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf), §2, “Finite Tree Automata.”
