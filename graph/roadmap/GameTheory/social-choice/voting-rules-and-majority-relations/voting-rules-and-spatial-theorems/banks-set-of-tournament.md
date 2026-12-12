# Banks set of a tournament

The Banks set of a tournament collects the top elements of its maximal transitive subtournaments; it is the tournament solution that describes sophisticated outcomes of amendment agendas.

**Setting.** Let $A$ be a finite nonempty set and $T\subseteq A\times A$ a tournament: for all distinct $a,b\in A$ exactly one of $a\,T\,b$ and $b\,T\,a$ holds, and $a\,T\,a$ never holds.

**Definition (Banks set).** A subset $B\subseteq A$ is transitive if the restriction of $T$ to $B$ is transitive, hence a strict linear order on $B$. A nonempty transitive $B$ is maximal if no transitive subset of $A$ strictly contains it. The top of a nonempty transitive $B$ is its unique element $\max_T B$ that beats every other element of $B$. The Banks set is

$$
\mathrm{BA}(T)=\{\max_T B : B\subseteq A \text{ is a maximal transitive subset}\}.
$$

**Equivalent form.** If a nonempty transitive $B$ admits no outside element beating all of $B$, every maximal transitive superset of $B$ has the same top as $B$. Conversely, every maximal transitive subset itself admits no such outside element. Thus $\mathrm{BA}(T)$ is also the set of tops of nonempty transitive subsets admitting no outside element beating all of their members.

**Basic facts.** $\mathrm{BA}(T)\neq\emptyset$; if $|A|=1$ then $\mathrm{BA}(T)=A$; if $T$ has a Condorcet winner $w$ (beating all others) then $\mathrm{BA}(T)=\{w\}$; and $\mathrm{BA}(T)$ is contained in the uncovered set of $T$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Banks, J. S. (1985). [Sophisticated voting outcomes and agenda control](https://doi.org/10.1007/bf00649265). Social Choice and Welfare.
