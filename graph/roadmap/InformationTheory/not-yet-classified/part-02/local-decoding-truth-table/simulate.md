# Costed simulation

Given a procedure $A$ returning an answer bit and a natural-number
cost at each coordinate, traverse $T$ using those computed bits. Return the output bit and the
sum of the costs of the calls plus one step for each node and the final leaf visited.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.4, proof of Lemma 24.4.6, p. 474. It substitutes a computation for each oracle query; the node, leaf and supplied answer costs are part of this finite tree model.
