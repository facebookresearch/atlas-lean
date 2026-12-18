# Many-one reducibility is transitive

Let $p$, $q$ and $r$ be predicates on primitive recursively encodable types $\alpha$, $\beta$ and $\gamma$. Say that $p$ is *many-one reducible* to $q$ when some computable function $f : \alpha \to \beta$ satisfies $p(a) \iff q(f(a))$ for all $a \in \alpha$. If $p$ is many-one reducible to $q$ and $q$ is many-one reducible to $r$, then $p$ is many-one reducible to $r$.
