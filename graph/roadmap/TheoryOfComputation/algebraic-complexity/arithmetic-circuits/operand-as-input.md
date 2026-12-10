# Operand with earlier results as inputs

An operand after $n$ steps becomes an operand
over the inputs $A \oplus \{0, \dots, n - 1\}$, in any number of nodes: a constant stays, an input
$a$ becomes the input $a$ on the left, and a reference to step $i$ becomes the input $i$ on the
right.
