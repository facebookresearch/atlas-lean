# Border and exact determinants of a given size

Let $\sigma$ be a finite set of variables and $n$ a natural number. An $n\times n$ complex affine pencil in the variables $X_v$ ($v\in\sigma$) is a matrix $A_0+\sum_{v\in\sigma}A_vX_v$ with $A_0,A_v\in\mathbb C^{n\times n}$; its determinant is a polynomial in $\mathbb C[X_v : v\in\sigma]$.

A polynomial $p\in\mathbb C[X_v : v\in\sigma]$ has a *size-$n$ exact determinant* if $n>0$ and $p$ is the determinant of one $n\times n$ complex affine pencil. It has a *size-$n$ border determinant* if $n>0$ and there is a sequence of $n\times n$ complex affine pencils whose determinants converge to $p$ coefficient by coefficient, that is, for every monomial the coefficients converge to the coefficient of that monomial in $p$. No bound on the entries of the pencils is imposed.

For a second finite set $\tau$ of variables, $b\in\mathbb C^\sigma$ and $B\in\mathbb C^{\sigma\times\tau}$, the *affine substitution* of $p$ is the polynomial in $\mathbb C[Y_w : w\in\tau]$ obtained by replacing each $X_v$ with $b_v+\sum_{w\in\tau}B_{v,w}Y_w$. Translation by $a\in\mathbb C^\sigma$, $p\mapsto p(a+X)$, is the case $\tau=\sigma$, $b=a$ and $B$ the identity matrix.

## Depends on

None.

## Sources

- OpenAI, [affine pencils, border and exact determinants and affine substitution](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.lean#L12-L33), the definitions of the challenge statement, repeated in [the solution's model](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/Model.lean#L126-L141) and [its affine substitution](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/Model.lean#L264-L266).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
