# Conjecture holds

Resolved true: Independent exact-integer computation verifies this counterexample. With the Lean
definition (a 0 = a 1 = 0, a 2 = 1, natAbs of the difference of the two decimal concatenations),
a(20) has 3869 digits and is divisible by 13^2 but not 13^3. So a(20) = 2^j 3^k s forces 13^2 |
s, s is not squarefree, and the universally quantified claim fails at n=20. The target is
already the negation 'not forall n>2, ...', so its polarity is holds, consistent with
resolved_true. The Lean indices equal OEIS offset-1 indices: a(3)=9, a(4)=72, a(5)=243 and a(12)
all match OEIS. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: OEIS A070823, https://oeis.org/A070823; formal-conjectures
OEIS/70823.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/70823.lean.
Moved from `OpenConjectures/NumberTheory/OeisA70823`.
