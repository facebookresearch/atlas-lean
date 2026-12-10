# SAT reduces to PARTIAL ORDER DIMENSION for height-one orders (fixed $K \ge 4$)

For every
fixed integer $K \ge 4$, an instance is the order matrix of a partial order on $n$ elements with
$K \le n^2$ and no chain of three elements (height at most one, counting arcs; orders with no arc
are allowed), and the question is whether the order has dimension at most $K$; a bit string that
does not encode such an instance, for example an order with $n^2 < K$, is a no-instance. The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1982), as recorded by Felsner, Mustaţă and Pergel
(2017), abstract and §1 (their height 2 counts the elements of a longest chain).
