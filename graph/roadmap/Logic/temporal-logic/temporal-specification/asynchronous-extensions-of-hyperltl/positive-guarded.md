# Positive Guarded

Predicate indices are de Bruijn indices. The predicate holds when every occurrence of the
predicate variable with index $x$ (shifted under each least fixpoint) lies under an even number of
negations if the polarity flag is true and under an odd number if it is false, and has a next
operator as its immediate parent (for an occurrence at the root, the guard flag says whether the
enclosing parent is a next). An intervening Boolean connective or fixpoint therefore does not count
as a direct next guard.
