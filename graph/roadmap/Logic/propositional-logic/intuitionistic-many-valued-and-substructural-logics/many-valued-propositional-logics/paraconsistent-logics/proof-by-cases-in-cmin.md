# Proof by cases in Cmin

Let $\Delta$ be any set of Cmin formulas and $A,B,C$ formulas of Cmin. Write $\vdash$ for Cmin derivability. Then

$$
\Delta\cup\{A\vee B\}\vdash C
\quad\Longleftrightarrow\quad
\bigl(\Delta\cup\{A\}\vdash C\ \text{ and }\ \Delta\cup\{B\}\vdash C\bigr).
$$

There is no finiteness assumption on $\Delta$, and the two alternatives need not be mutually exclusive.

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)

## Proof depends on

- [Deduction metatheorem for Cmin](the-hilbert-calculus-cmin.md), in the Remarks.

## Expansion

Check the order of the two antecedents in (Min8) and the discharge of each alternative with the deduction metatheorem.

## Sources

The result is derived here using the axiom schemas and derivation convention of [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md).
