# Output arrival times are bounded by the circuit depth for any nonnegative delay bound

Let a circuit have gate delays at most $D$, where $D \ge 0$ (delays may be negative), and input
arrival times at most $a_0$, where $a_0 \ge 0$. Then every designated output arrives no later than
$a_0 + D \cdot d$, where $d$ is the depth of the circuit. The depth of an input wire is $0$, and the depth of a gate is one plus the maximum of $0$ and the depths of its input wires (so a gate with no inputs has depth $1$); the depth of a circuit is the largest depth of its designated outputs ($0$ if there are none).
