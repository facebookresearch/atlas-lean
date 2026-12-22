# Cantor’s ternary set

Define subsets $C_n$ of the real line by $C_0=[0,1]$ and $C_{n+1}=\{x/3 : x\in C_n\}\cup\{(2+x)/3 : x\in C_n\}$. The Cantor ternary set is the intersection of all the $C_n$.

## Idea

Each step removes the open middle third of every remaining interval. What survives is compact, has no isolated points and contains no interval.

## Statements

- [The ternary Cantor set as an intersection (`cantorSet`)](the-ternary-cantor-set-as-an-intersection.md)
- [The Cantor set is compact (`isCompact_cantorSet`)](the-cantor-set-is-compact.md): Serves the main definition: it records a basic property of the set defined there.
