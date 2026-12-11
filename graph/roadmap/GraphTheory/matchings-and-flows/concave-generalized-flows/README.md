# Concave generalized flows

In a concave generalized flow on a finite network, the flow leaving each arc is an increasing concave function of the flow entering it, and the problem is to maximize the excess delivered to a sink, or to minimize a weighted violation of the nonnegative-excess constraints at all nodes.

## Idea

Generalized flows let flow be gained or lost along arcs; concave gains model diminishing returns along a network. Végh studies algorithms for the concave problem with oracle access to the gain functions, and its relation to convex programs for market equilibria, such as the Eisenberg–Gale program; the source's Theorem 1 concerns the running time of its algorithm and its Section 3 the market applications. This card states the problem only.

## Statements

- [The concave generalized flow problem](concave-generalized-flow-problem.md)

## Sources

- L. A. Végh, "Concave generalized flows with applications to market equilibria", *Mathematics of Operations Research* 39(2):573–596, 2014, <https://doi.org/10.1287/moor.2013.0623>: Section 2 (the linear and concave sink formulations, the symmetric formulation, the complexity model and Theorem 1) and Section 3 (the market applications).
