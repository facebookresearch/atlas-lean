# Encode

The bit string of a machine: `bitEncode` of the tuple of its alphabet size, its states as their
four flags (`readsRight`, `initial`, `halting`, `final`), its dimension in unary (that many copies
of `true`), its weight table with each entry given by its sign and magnitude (`signMagnitude`), its
edges as their `source`, symbol code (`Symbol.code`), `target` and `weight`, its number of witnesses
in unary, and the tokens of its test formula. The unary dimension and witness count keep the arities
from being succinct exponentially large dimensions; all coordinate values remain binary.
