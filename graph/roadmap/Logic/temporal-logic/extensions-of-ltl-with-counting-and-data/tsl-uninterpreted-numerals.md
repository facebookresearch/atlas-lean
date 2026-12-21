# A TSL formula forces equality on encoded numerals

Let $z$ be a constant symbol, $f$ a unary function symbol, and $R$ a binary predicate symbol, all uninterpreted. Write $f^0(z)=z$ and $f^{k+1}(z)=f(f^k(z))$ for each nonnegative integer $k$. If an execution satisfies the temporal stream logic formula $\varphi_{\mathrm{num}}$ described below under an interpretation on a nonempty domain, then under that interpretation $R(f^a(z),f^b(z))$ holds exactly when $a=b$, for every pair of nonnegative integers $a,b$.

The formula constrains only three distinct cells $e,x,b$. At time zero it assigns $z$ to each cell, leaving their initial values arbitrary. At every step from time one onward it requires $R(e,e)$ and updates $e$ to $f(e)$. At those same steps, if $R(x,b)$ holds, it updates $x$ to $z$ and $b$ to $f(b)$, and requires both $R(b,f(b))$ and $R(f(b),b)$ to be false. If $R(x,b)$ fails, it updates $x$ to $f(x)$, leaves $b$ unchanged by a self-update, and requires both $R(x,f(b))$ and $R(f(b),x)$ to be false. All tests and update right-hand sides use the current cell values.

## Depends on

- [Temporal stream logic modulo theories](temporal-stream-logic-modulo-theories.md)

## Proof depends on

- [Satisfies At check](satisfies-at-check.md)
- [Satisfies At update](satisfies-at-update.md)

## Sources

- Bernd Finkbeiner, Philippe Heim and Noemi Passing, "Temporal Stream Logic modulo Theories", FoSSaCS (2022), doi:10.1007/978-3-030-99253-8_17; full version arXiv:2104.14988v2, Section 5, Lemma 3, p. 12.
