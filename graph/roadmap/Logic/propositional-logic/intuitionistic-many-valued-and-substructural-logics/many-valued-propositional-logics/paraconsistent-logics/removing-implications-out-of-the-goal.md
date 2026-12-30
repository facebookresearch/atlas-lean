# Removing implications out of the goal in Cmin

Let $\Delta$ and $\Sigma$ be arbitrary sets of Cmin formulas and $G$ a Cmin formula. Then

$$
\Delta\cup\{G\to D:D\in\Sigma\}\vdash_{\mathrm{C_{min}}}G
\quad\Longleftrightarrow\quad
\Delta\vdash_{\mathrm{C_{min}}}G.
$$

The conclusion must be the common antecedent $G$. Both premise sets may be infinite.

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)

## Proof depends on

- [Proof by cases in Cmin](proof-by-cases-in-cmin.md)

## Expansion

Check the use of (Min9) for a single extra premise and the finite support of a derivation for the general case.

## Sources

The result is derived here using the axiom schemas and derivation convention of [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md).
