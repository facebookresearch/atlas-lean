# Boolean circuits in the adjacency-matrix representation

A single-output Boolean circuit with $n\ge 0$ inputs is a finite directed
acyclic graph. It has a vertex for each of the $n$ input positions and a
marked output vertex. Its other vertices are binary AND and OR gates, unary
NOT gates, or constants with no incoming wires. An input vertex has no
incoming wires. A gate takes the values at its predecessors as arguments;
the circuit's value is that of the designated output. The size $m$ counts
all vertices, including the inputs. Constants allow fixed bits, in
particular both possible values at input length zero. When $n>0$, constant
$0$ can instead be computed as $x_1\land\neg x_1$ and constant $1$ as
$x_1\lor\neg x_1$, where $x_1$ is the first input bit.

An explicit description consists of a binary size field, a table of $m$
labels in vertex-number order, and the $m$ by $m$ Boolean adjacency matrix
in row order. Entry $(i,j)$ denotes a wire from $i$ to $j$. A label gives
the operation or input number and marks the designated output. The size
field can be made self-delimiting and the labels fixed-width once $n$ and
$m$ are known. The encoding does not require topological numbering.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  §6.1 and §6.2.1; [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Definitions 6.1 (Boolean circuits), 6.2 (circuit families), and 6.5
  (adjacency matrix and labels). The constant labels specify the fixed-bit
  convention used here.
