# Number parametrization of lightface Pi-one-one relations

For every $n\ge 0$ there is a lightface $\Pi^1_1$ relation
$G_n\subseteq\mathbb N\times\mathbb N^n$ such that every lightface $\Pi^1_1$
relation $P\subseteq\mathbb N^n$ is a section of $G_n$: for some $e\in\mathbb N$,
$P(x)$ holds exactly when $G_n(e,x)$ holds. Use the function-oracle classes,
and identify tuples of numbers with their effective codes.

For each $\ell,n\ge 0$ there is a total computable injection
$s_{\ell,n}:\mathbb N^{1+\ell}\to\mathbb N$ such that
$G_{\ell+n}(e,y,x)$ holds exactly when $G_n(s_{\ell,n}(e,y),x)$ holds, for all
$e\in\mathbb N$, $y\in\mathbb N^\ell$, and $x\in\mathbb N^n$. The empty tuple is
allowed.

## Depends on

- [The analytical class $\Pi^1_n$](../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi.md)

## Proof depends on

- [Kleene's normal form for lightface $\Pi^1_1$ sets](kleene-pi-one-one-normal-form.md)
- [Parametrized s-m-n theorem](../exists-computable-code.md)

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), Lemma 3D.3, equations (37)–(38), specialized to no free function variables.
