# Variable list for Davis–Putnam elimination

For a CNF formula $\varphi$, the list of the
variables occurring in the literals of $\varphi$, each listed exactly once, in order of first
occurrence when the clauses of $\varphi$, and the literals within each clause, are read from left
to right.

Here $\varphi$ is a list of clauses and each clause a list of literals $(x, b)$, a variable
$x \in \mathbb{N}$ with a polarity $b$. The list is obtained by concatenating the variables of all
literals of $\varphi$, clause by clause, and erasing repeated entries.
