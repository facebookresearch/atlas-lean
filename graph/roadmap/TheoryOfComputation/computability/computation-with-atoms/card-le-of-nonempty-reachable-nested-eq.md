# Reachable-configuration bound over nested equality atoms

**Reachable-configuration bound over nested equality atoms** (multi-register automata over
`(Atom₁ × Atom₂, =₁, =)`, building on Klin, Lasota and Toruńczyk, FoSSaCS 2021): let `Atom₁` and
`Atom₂` be infinite and `Q` finite. If the `r`-register automaton `A` is unambiguous and accepts
every word, then for every word `w`, any finite set `Y` consisting exactly of the configurations
reachable along `w` with nonempty configuration language has `Y.card ≤ nestedUniversalBound Q r`.
