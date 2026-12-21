# Size-bounded circuit description

On $m$ primary inputs choose a gate count $s\le m$,
one two-input instruction for each of its $s$ topologically ordered gates, and one of the
$m+s$ available wires as the output. The class counts descriptions even if they agree on all
inputs. All unary and constant gates are included as truth tables ignoring arguments when a
wire is available.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1, Proposition 7.8, pp. 218–219; The source bounds the number of nonuniform tests; here descriptions include a topologically ordered gate sequence and a selected output wire.
