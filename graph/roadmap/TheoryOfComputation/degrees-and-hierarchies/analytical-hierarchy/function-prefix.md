# Reduced quantifier prefix

For a [prenex oracle formula](analytical-formula.md) with any numbers of free function and number arguments,
read the quantifiers from outermost to innermost. Keep each quantifier over functions $\mathbb N\to\mathbb N$
(type $1$) as $\exists$ or $\forall$, and discard every quantifier over $\mathbb N$ (type $0$).
The resulting list is the *reduced prefix*. It is empty for an atom or a formula with only number quantifiers.
