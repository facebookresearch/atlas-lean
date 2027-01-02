# Majority consistency on median spaces

Issue-by-issue majority voting on the properties of an alternative always describes a feasible alternative, for every odd electorate and every profile of ideal points, exactly when the space of alternatives is a median space.

**Setting.** A *property space* is a pair $(X,\mathcal H)$ where $X$ is a finite set with $|X|\ge 2$ and $\mathcal H$ is a family of nonempty proper subsets of $X$ (properties) such that $H\in\mathcal H$ implies $X\setminus H\in\mathcal H$, and for all $x\ne y$ some $H\in\mathcal H$ has $x\in H$, $y\notin H$. A subfamily $\mathcal G\subseteq\mathcal H$ is *critical* if $\bigcap\mathcal G=\emptyset$ but $\bigcap(\mathcal G\setminus\{G\})\ne\emptyset$ for every $G\in\mathcal G$. The space is a *median space* if every critical family has exactly two members.

For an odd number $n$ of voters with ideal points $x_1,\dots,x_n\in X$, *issue-wise majority* accepts the properties

$$
\mathcal M(x_1,\dots,x_n)=\{H\in\mathcal H : |\{i : x_i\in H\}|>n/2\}.
$$

**Theorem (Nehring-Puppe 2007).** For every odd $n\ge 3$, the set $\bigcap\mathcal M(x_1,\dots,x_n)$ is nonempty for all $x_1,\dots,x_n\in X$ if and only if $(X,\mathcal H)$ is a median space. In that case the intersection is a single point, the median of $x_1,\dots,x_n$.

## Expansion

- Odd n makes issue-wise majority pick exactly one of H and its complement for every property H.
- If every critical family has two members, any two majority-accepted properties are held by a common voter, hence intersect, and pairwise intersection then implies nonempty total intersection.
- If a critical family of size at least 3 exists, split the voters into three groups each a strict minority, giving group j a top in all members except the j-th.
- Then every member of the critical family is majority-accepted, so the majority outcome is empty.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Nehring and Puppe (2007), The structure of strategy-proof social choice, Part I: General characterization and possibility results on median spaces, Journal of Economic Theory 135, 269-305](https://doi.org/10.1016/j.jet.2006.04.008)
