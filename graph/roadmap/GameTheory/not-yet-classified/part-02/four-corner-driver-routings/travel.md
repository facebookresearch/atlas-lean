# Travel cost with a fixed opposing route on the four-corner network

Label the corners $A,B,C,D$ in cyclic order by $0,1,2,3$. For two finite walks along its sides,
charge the first walk per traversal. On $AB,BC,CD,DA$ the respective charges are $3,1,2,1$
when the other walk does not use the road, or $6,2,4,5$ when it uses it in either direction.
Only the presence, not the number of traversals, of the other driver matters.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.17, p. 97, for the diagram's solo and shared costs. The per-traversal convention for walks with repetitions is defined here; its equivalence to using simple routes at equilibrium is proved here.
