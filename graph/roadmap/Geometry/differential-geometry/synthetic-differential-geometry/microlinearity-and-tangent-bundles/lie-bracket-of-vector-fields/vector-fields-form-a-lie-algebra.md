# Vector fields form a Lie algebra

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object satisfying the Kock–Lawvere axiom, and let $M$ be
infinitesimally linear and have Property W. Write $C=R^M$.
For a vector field $X$ and a function $f:M\to R$, write $X(f):M\to R$ for its
directional derivative, characterized by

$$
f(X(m,d))=f(m)+d\,X(f)(m)\qquad(d\in D).
$$

Let $\operatorname{Der}_R(C,C)\subseteq C^C$ be the object of $R$-derivations of
the $R$-algebra $C$, an $R$-Lie module over $C$ with the commutator bracket
$[\delta_1,\delta_2]=\delta_1\circ\delta_2-\delta_2\circ\delta_1$ and pointwise
multiplication by functions.
The directional-derivative morphism is

$$
\sigma:\operatorname{Vect}(M)\longrightarrow\operatorname{Der}_R(C,C),
\qquad \sigma(X)(f)=X(f).
$$

Assume $\sigma$ is a **monomorphism**: injectivity is required at every stage, not
just on global points. Then the commutator bracket of vector fields is
$R$-bilinear, antisymmetric, $[X,Y]+[Y,X]=0$, and satisfies the Jacobi identity

$$
[X,[Y,Z]]+[Y,[Z,X]]+[Z,[X,Y]]=0.
$$

Thus $\operatorname{Vect}(M)$ is an $R$-Lie algebra object. With its $C$-module
structure and the directional-derivative action, it also satisfies

$$
[X,f\cdot Y]=X(f)\cdot Y+f\cdot[X,Y].
$$

This is the Lie-module structure over $R^M$ in the source. The bracket is bilinear
over the constant scalars $R$, not over all functions in $R^M$.

## Proof sketch

The directional-derivative identities show that $\sigma$ is $C$-linear and preserves
brackets. The Lie-module identities of $\operatorname{Der}_R(C,C)$ transfer along the
monomorphism $\sigma$.

## Depends on

- [Lie bracket of vector fields](lie-bracket-of-vector-fields.md)
- [Vector fields form a module over the functions](../vector-fields-and-infinitesimal-transformations/vector-fields-form-a-module.md)
- [Directional derivative along a vector field](../directional-derivatives/directional-derivative.md)
- [Rules for directional derivatives](../directional-derivatives/rules-for-directional-derivatives.md)
- [Derivations of an algebra object form a Lie module](derivations-form-a-lie-module.md)

## Proof depends on

- [Directional derivatives along combinations and brackets of vector fields](directional-derivatives-of-brackets.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, §I.11, equations
  (11.1)–(11.7), Theorem 11.1 and its proof, including its injectivity hypothesis
  and equation (11.8).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
