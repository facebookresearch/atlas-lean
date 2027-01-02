# Whether a counter machine has an infinite run from some configuration is undecidable

A deterministic counter machine has finitely many lines and $k$ counters with values in $\mathbb{N}$. Each line either
halts, or adds one to a counter and goes to a given line, or tests a counter: if it is zero, the machine goes to one given
line, and otherwise it subtracts one and goes to another given line. A configuration consists of a line and the values of
the $k$ counters, and is arbitrary: it need not be reachable from an initial configuration.

No algorithm decides, given a deterministic machine with four counters, whether there is a configuration from which its
run is infinite.

## Expansion

A good expansion treats machines with two counters, and credits the result to a source with its exact location.

## Depends on

- [Two-counter machines are universal](two-counter-machines-are-universal.md), for counter machines and their halting problem

## Proof depends on

- [Two-counter machines are universal](two-counter-machines-are-universal.md), for the undecidability of the halting problem of two-counter machines started
  with zero counters

## Sources

- The result is derived here.
